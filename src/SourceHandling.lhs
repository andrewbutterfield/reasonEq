\chapter{Theory Load and Generate}
\begin{verbatim}
Copyright  Andrew Butterfield (c) 2018-25

LICENSE: BSD3, see file LICENSE at reasonEq root
\end{verbatim}
\begin{code}
{-# LANGUAGE PatternSynonyms #-}
module SourceHandling (
  term_syntax
, loadTheory, genTheory
-- ,loadTerm, genTerm, loadType, genType, loadSideCond, genSideCond
, compareIPTheories
)
where

import Data.Maybe(fromJust)
import qualified Data.Set as S
import Data.Map (Map)
import qualified Data.Map as M
import Data.List 
import Data.Char

--import NotApplicable
import YesBut
import Control
import Utilities
import Symbols
import LexBase
import Variables
import Types
import AST
import VarSetPred
import SideCond
import Laws
import VarData
import Assertions
import Theories
import REQ.Abs
import REQ.Par (myLexer,pThry)
import REQ.Print (printTree)
import TestRendering
import StdTypeSignature
import StdSignature

-- We really need more XSignature files in builtin
import Lists
import Arithmetic

import Debugger
\end{code}


\section{Load-Generate Intro.}

We provide a grammar for theory files defined using LBNF (\h{BNFC/UTP}).
The plan is that we will use this as the main way 
to create new/edit existing theories,
so we don't have to use Haskell modules for this purpose.

Parsers and prettyprinters are already implemented, 
for theories, terms, types and side-conditions.
All we have to provide here are mapping functions 
between the LBNF abstract types and the concrete \reasonEq\ types,
as well as relevant file handling.

\begin{code}
term_syntax = ["see reasonEq/bnfc/REQ.lbnf"]

loadTheory :: MonadFail mf => TheoryDAG -> String -> mf Theory
loadTheory thrys text 
  = case pThry (myLexer text) of
      Left err    ->  fail $ unlines ["loadTheory failed",err]
      Right thry  ->  thry2theory thry
\end{code}

Here we want some nice line-breaks.
\begin{code}
genTheory :: Theory -> String
genTheory theory 
  = let (Thr dynThNm dynDeps items) = theory2thry theory
    in unlines'
         [ "Theory "++printTree dynThNm++" ."++printDeps dynDeps
         , process (groupItems items) ]

printDeps :: [DynVar] -> String
printDeps deps
  | null deps = " ."
  | otherwise = "\n  "++printTree deps++" ."


groupItems :: [Item] -> ([Item],[Item],[Item],[Item])
groupItems items = grp ([],[],[],[]) items
  where 
  grp (sfed,slced,swal,sjnoc) [] 
    = (reverse sfed,reverse slced,reverse swal,reverse sjnoc)
  grp (sfed,slced,swal,sjnoc) 
      (itm@(DefObs _):items) = grp (itm:sfed,slced,swal,sjnoc) items
  grp (sfed,slced,swal,sjnoc) 
      (itm@(DefExpr _):items) = grp (itm:sfed,slced,swal,sjnoc) items
  grp (sfed,slced,swal,sjnoc) 
      (itm@(DefPred _):items) = grp (itm:sfed,slced,swal,sjnoc) items
  grp (sfed,slced,swal,sjnoc) 
      (itm@(DefStatic _):items) = grp (itm:sfed,slced,swal,sjnoc) items
  grp (sfed,slced,swal,sjnoc) 
      (itm@(DeclVar _ _ _):items) = grp (sfed,itm:slced,swal,sjnoc) items
  grp (sfed,slced,swal,sjnoc) 
      (itm@(DeclDFlt _ _ _):items) = grp (sfed,itm:slced,swal,sjnoc) items
  grp (sfed,slced,swal,sjnoc) 
      (itm@(DeclDLVar _ _ _):items) = grp (sfed,itm:slced,swal,sjnoc) items
  grp (sfed,slced,swal,sjnoc) 
      (itm@(DeclASet _ _):items) = grp (sfed,itm:slced,swal,sjnoc) items
  grp (sfed,slced,swal,sjnoc) 
      (itm@(Law _ _ _ _):items) = grp (sfed,slced,itm:swal,sjnoc) items
  grp (sfed,slced,swal,sjnoc) 
      (itm@(Conj _ _ _):items) = grp (sfed,slced,swal,itm:sjnoc) items

process :: ([Item],[Item],[Item],[Item]) -> String
process (defs,decls,laws,conjs)
  = display defs ++ display decls ++ display laws ++ display conjs
 
display :: [Item] -> String
display [] = ""
display items@(_:_) = '\n' : unlines (map genItem items)

genItem :: Item -> String
genItem item = printTree item
\end{code}



\section{Conversions}

Here we provide bidirectional conversions between the native \reasonEq\ types
and those used in \h{bnfc/REQ}.

We start with variables, followed by theories, 
because known variable data along with some defaults is needed to resolve
a range of ambiguous situations.
This requires passing this known data down to the conversions 
for the sub-components: terms, types, side-conditions, and variables.

\subsection{Variable Handling}

Due to the limitations of what can be expressed using LBNF,
we have a specific way of encoding \reasonEq\ \h{Variable}s.
The \h{VarClass} type is a straightforward match against \h{VClass}.
However, we use a \h{DynVar} to encode both the \h{Identifier}
and the \h{VarWhen} component, as follows 
(assume here that $v$ contains only alphanumeric characters):
\begin{eqnarray*}
    v & v &  \text{Static}
\\ \_v & 'v & \text{Before}
\\ v\_ & v' & \text{After}
\\ v\_d & v_d & \text{During}
\end{eqnarray*}
We don't handle textual variables just yet.

\begin{code}
dynvar2idwhen :: DynVar -> (Identifier,VarWhen)
dynvar2idwhen (DynVar "") = (jId "null_variable",Static)
dynvar2idwhen (DynVar "_") = (jId "null_variable",Before)
dynvar2idwhen (DynVar ('_':rest)) = (jId rest,Before)
-- look for last of the remaining underscores, if any
dynvar2idwhen (DynVar dv)
  = case findlast (== '_') dv of
      Nothing           ->  (jId dv,Static)
      Just (before,[])  ->  (jId before,After)
      Just (before,d)   ->  (jId before,During d)
\end{code}

\begin{code}
idwhen2dynvar :: String -> VarWhen -> DynVar
idwhen2dynvar i Static      =  DynVar i
idwhen2dynvar i Before      =  DynVar ('_':i)
idwhen2dynvar i After       =  DynVar (i++['_'])
idwhen2dynvar i (During d)  =  DynVar (i++('_':d))
\end{code}

\subsubsection{Default Variable Attributes}

Given a variable represented using a \h{DynVar} ($x, \_x, x\_, x\_d $), 
we can easily determine the temporality of the variable, 
but not its class.
For variable identifiers that are a single character,
we define defaults for the class, 
based on common usage in UTP material, 
as evidenced in the book\cite{UTP-book}:

\begin{tabular}{|c|l|}
\hline
   A--L,N,P--R,T--Z & Predicate, Static, bool (!)
\\ M,S,O & Obs, Dynamic  -- model/script/all observations
\\ a--h & Expr, Static
\\ i--n & Obs, Static
\\ p--s & Pred, Before, bool 
\\ u--z & Obs, Dynamic
\\ \multicolumn{2}{|c|}{not sure about o or t}
\\\hline
\end{tabular}


For longer variables we use the above table with their first character,
if they are not explicitly listed in the table.
\begin{code}
mkDefault :: [(String,a)] -> Map String a
mkDefault [] = M.empty
mkDefault ((keys,thing):rest)
  = splitKeys thing keys $ mkDefault rest

splitKeys :: a -> [Char] -> Map String a -> Map String a
splitKeys _ [] defaults = defaults
splitKeys thing (key:keys) dflts
  = M.insert [key] thing $ splitKeys thing keys dflts

defaultClasses :: Map String VarClass
defaultClasses = mkDefault
  [(['A'..'L']++['N']++['P'..'R']++['T'..'Z'],PredV)
  ,("MSO",ObsV)
  ,("abcdefgh",ExprV),("ijklmn",ObsV),("pqrs",PredV),("uvwxyz",ObsV)]

defaultTypes :: Map String Type
defaultTypes = mkDefault
  [(['A'..'L']++['N']++['P'..'R']++['T'..'Z'],bool)
  ,("MSO",ArbType)
  ,("abcdefgh",ArbType),("ijklmn",ArbType),("pqrs",bool),("uvwxyz",ArbType)]

defaultWhen :: Map String VarWhen
defaultWhen = mkDefault
  [(['A'..'L']++['N']++['P'..'R']++['T'..'Z'],Static)
  ,("MSO",During "")
  ,("abcdefghijklmn",Static),("pqrs",Before),("uvwxyz",During "")]

-- ! keep domain of above maps the same !!!!!!!!
defaultOK 
  = M.keys defaultClasses == M.keys defaultTypes
    &&
    M.keys defaultTypes == M.keys defaultWhen
\end{code}

\newpage
Bringing it all together:
\begin{code}
type DefaultTriple = (Type,VarClass,VarWhen)
type Defaults = Map String DefaultTriple
initialDefaults :: Defaults
initialDefaults
  = M.fromList $ map mrgDefaults 
     $ ( zip3 (M.toList defaultTypes) 
              (M.toList defaultClasses) 
              (M.toList defaultWhen) )
mrgDefaults ((c1,w1),(c2,w2),(c3,w3)) =  (c1,(w1,w2,w3))
-- no error checking just now! hope that c1==c2==c3 !
\end{code}
Here \h{During ""} is code for ``any dynamic'' (before,after,during).

We provide a way to convert \h{Defaults} into a default \h{VarTable},
simply by entering the variables as \h{KnownVar}s
\begin{code}
default2vartable :: Defaults -> VarTable
default2vartable defs
  = insertDef2VT (newNamedVarTable "defaults") (M.toList defs)

insertDef2VT vt [] = vt
insertDef2VT vt ((nc,(typ,vc,vw)):rest)
  = case addKnownVar (Vbl (jId nc) vc vw) typ vt of
      Nothing   ->  insertDef2VT vt rest
      Just vt'  ->  insertDef2VT vt' rest
\end{code}


The above defaults can be overridden using the default \h{.utp} items.
\begin{code}
isDefItem :: Item -> Bool
isDefItem (DefObs _) = True;
isDefItem (DefExpr _) = True;
isDefItem (DefPred _) = True;
isDefItem (DefStatic _) = True;
isDefItem (DeclDFlt _ _ _) = True
isDefItem _ = False
\end{code}

\begin{code}
defs2defaults :: Defaults -> [Item] -> Defaults
defs2defaults currentdefs []  = currentdefs
defs2defaults currentdefs (def:defs) 
  = defs2defaults (def2default currentdefs def) defs

def2default :: Defaults -> Item -> Defaults
def2default currdefs (DefObs dynvars)    
                        = changedefs setObs currdefs dynvars
def2default currdefs (DefExpr dynvars)   
                        =  changedefs setExpr currdefs dynvars
def2default currdefs (DefPred dynvars)   
                        =  changedefs setPred currdefs dynvars
def2default currdefs (DefStatic dynvars) 
                        =  changedefs setStatic currdefs dynvars
def2default currdefs (DeclDFlt vc dynvar typ) 
                        =  changedefs id currdefs [dynvar]
def2default currdefs _  =  currdefs --shouldn't occur

changedefs ::
  (DefaultTriple -> DefaultTriple)
  -> Map String DefaultTriple
  -> [DynVar]
  -> Map String DefaultTriple
changedefs chg currdefs [] = currdefs
changedefs chg currdefs (dynvar:dynvars)
  = changedefs chg (changedef chg dynvar currdefs) dynvars

changedef ::
  (DefaultTriple -> DefaultTriple)
  -> DynVar
  -> Map String DefaultTriple
  -> Map String DefaultTriple
changedef chg dyn currdefs
  = case M.lookup i currdefs of
      Nothing       ->  M.insert i (chg (ArbType,ObsV,vw)) currdefs
      Just currdef  ->  M.insert i (chg currdef)           currdefs
  where
    (Identifier i _,vw) = dynvar2idwhen dyn
    -- c = head i
setObs,setExpr,setPred,setStatic :: DefaultTriple -> DefaultTriple
setObs     (t, _,vw)  = (t   , ObsV , vw    )
setExpr    (t, _,vw)  = (t   , ExprV, vw    )
setPred    (_, _,vw)  = (bool, PredV, vw    )
setStatic  (t,vc,_ )  = (t   , vc   , Static)
\end{code}

\newpage
\subsubsection{Var-Table Conversions}

We need to include the defaults disucssed above here,
as they are needed to generate terms,
and terms are recorded in \h{VarTables}s.

\begin{code}
type Context = (Defaults,VarTable)
\end{code}

\begin{code}
isDeclItem :: Item -> Bool
isDeclItem (DeclVar _ _ _)    =  True
-- isDeclItem (DeclDFlt _ _ _)   =  True
isDeclItem (DeclDLVar _ _ _)  =  True
isDeclItem (DeclASet _ _)     =  True
isDeclItem _                  =  False
\end{code}

\begin{code}
decls2vartable :: MonadFail mf => [Item] -> Context -> mf Context
decls2vartable [] ctxt = return ctxt
decls2vartable (item:items) ctxt = do
  ctxt' <- decl2vtentry item ctxt
  decls2vartable items ctxt'

decl2vtentry :: MonadFail mf => Item -> Context -> mf Context

decl2vtentry (DeclVar vclass dvar (KV sbbl typ)) (dflts,vtbl) = do
  let vc = vclass2varclass vclass
  let (id,vw) = dynvar2idwhen dvar
  let var = Vbl id vc vw -- dflts ?
  let t = typ2type typ
  vtbl' <- case sbbl of
    Na  ->  addKnownVar var t vtbl
    SB  ->  addKnownConstructor var t True  vtbl
    NS  ->  addKnownConstructor var t False vtbl
  return (dflts,vtbl')

decl2vtentry (DeclDFlt vclass dvar typ) (dflts,vtbl) = do
  let vc = vclass2varclass vclass
  let (id,vw) = dynvar2idwhen dvar
  let var = Vbl id vc vw -- dflts ?
  let t = typ2type typ
  vtbl' <- addDefaultVar var t vtbl
  return (dflts,vtbl')

decl2vtentry (DeclDLVar vclass dvar dvars) (dflts,vtbl) = do
  let vc = vclass2varclass vclass
  let (id,vw) = dynvar2idwhen dvar
  let lvar = Vbl id vc vw
  let ids = map dynvar2idwhen dvars
  let gvars = map (StdVar . mkVTableKeyVar vc) ids
  vtbl' <- addKnownVarList lvar gvars vtbl
  return (dflts,vtbl')

decl2vtentry (DeclASet vclass dvar) (dflts,vtbl) = do
  let vc = vclass2varclass vclass
  let (id,vw) = dynvar2idwhen dvar
  let asvar = Vbl id vc vw
  vtbl' <- addAbstractVarSet asvar vtbl
  return (dflts,vtbl')
  
decl2vtentry item (dflts,vtbl) 
  = fail  ("decl2vtentry nyfi: "++show item)

vclass2varclass :: VClass -> VarClass
vclass2varclass VarObs   =  ObsV
vclass2varclass VarExp   =  ExprV
vclass2varclass VarPred  =  PredV

mkVTableKeyVar :: VarClass -> (Identifier,VarWhen) -> Variable
mkVTableKeyVar vc (id,vw) = Vbl id vc vw
\end{code}


\newpage
\subsection{Thry to Theory}

\begin{code}
thry2theory :: MonadFail mf => Thry -> mf Theory
thry2theory (Thr thNm deps items)
  = items2theory items $
    thName_ (dyn2str thNm) $
    thDeps_ (map dyn2str deps) $
    nullTheory

dyn2str (DynVar str) = str

items2theory :: MonadFail mf => [Item] -> Theory -> mf Theory
items2theory items thry = do
  let (defs,rest) = partition isDefItem items
  let (decls,asserts) = partition isDeclItem rest
  let defaults = defs2defaults initialDefaults defs
  ctxt@(_,knwn) 
    <- decls2vartable decls (defaults, newNamedVarTable $ thName thry)
  (lws,cnjs) <- asserts2asns ctxt asserts 
  return $ conjs_ cnjs $ laws_ lws $ known_ knwn thry
\end{code}


\newpage
\subsubsection{Assertion Conversions}

\begin{code}
asserts2asns :: MonadFail mf 
             => Context -> [Item] -> mf ([Law],[NmdAssertion])
asserts2asns ctxt asserts = ass2asns ctxt [] [] asserts
ass2asns ctxt swal sjnoc [] = return (reverse swal,reverse sjnoc)
ass2asns ctxt swal sjnoc (Law ltyp dv tm sc : rest) = do
  ll <- law2Law ctxt ltyp dv tm sc
  ass2asns ctxt (ll++swal) sjnoc rest
ass2asns ctxt swal sjnoc (Conj dv tm sc : rest) = do
  cnj <- conj2Conj ctxt dv tm sc
  ass2asns ctxt swal (cnj:sjnoc) rest
ass2asns ctxt swal sjnoc (itm : rest)
  = fail ("asserts2asns: did not expect "++show itm)


-- we only keep axioms in .utp files !
law2Law :: MonadFail mf 
        => Context -> LawType -> DynVar -> Trm -> SCond -> mf [Law]
law2Law ctxt LAxiom dv tm sc = do
  nasn <- conj2Conj ctxt dv tm sc
  return [(nasn,Axiom)]
law2Law _ _ _ _ _ = return [] -- ignore proofs, and assumptions

conj2Conj :: MonadFail mf 
        => Context -> DynVar -> Trm -> SCond -> mf NmdAssertion
conj2Conj ctxt (DynVar v) trm scond = do
  term <- trm2term ctxt trm
  sidecond <- scond2sidecond ctxt scond
  return (v,mkAsn term sidecond)
\end{code}

\newpage
\subsection{Theory to Thry}

\begin{code}
theory2thry :: Theory -> Thry
theory2thry theory 
  = Thr (DynVar $ thName theory)
        (map DynVar $ thDeps theory)
        (   (known2items $ known theory)
         ++ (concat $ map law2Item $ laws theory)
         ++ (map nmdassn2Item $ conjs theory))
\end{code}

\subsubsection{VarTable to Items}

\begin{code}
known2items :: VarTable -> [Item]
known2items vt
  =    (vtable2items $ vtList vt)
    ++ (stable2items $ stList vt) 
    ++ (dtable2items $ dtList vt) 

vtable2items vtl = map vmr2item  vtl
stable2items stl = map lvmr2item stl
dtable2items dtl = map dlvr2item dtl

vmr2item :: (Variable, VarMatchRole) -> Item

vmr2item (v,(KnownVar typ msub))
  = let (vcls,dynvar) = v2cdyn v
    in  DeclVar vcls dynvar (KV (msubable2sbbl msub) (type2typ typ))
vmr2item (v,(DefaultType typ))
  = let (vcls,dynvar) = v2cdyn v
    in DeclDFlt vcls dynvar (type2typ typ)
-- NYI:
-- KnownTerm trm
-- GenericVar
-- InstanceVar
-- UnknownVar
vmr2item vmr = error ("NYFI: vmr2item "++show vmr)

v2cdyn :: Variable -> (VClass,DynVar)
v2cdyn (Vbl (Identifier i _) vc vw) 
  = (varclass2vclass vc,idwhen2dynvar i vw)

msubable2sbbl :: Maybe Subable -> SBBL
msubable2sbbl Nothing       =  Na
msubable2sbbl (Just False)  =  NS
msubable2sbbl (Just True)   =  SB

lvmr2item :: (Variable, LstVarMatchRole) -> Item
lvmr2item (v,AbstractSet)
  = let (vcls,dynvar) = v2cdyn v
    in  DeclASet vcls dynvar
-- NYI:
-- KnownVarList vl vars len
-- KnownVarSet  vs vars siz
-- AbstractList
-- UnknownListVar
lvmr2item vlvmr = error ("NYI: lvmr2item "++show vlvmr)

dlvr2item :: (IdAndClass,DynamicLstVarRole) -> Item
dlvr2item (iac,DynamicList vis _ _ _) -- last 3 are derivable from first!
  = let (vcls,dynvar) = v2cdyn $ iac2var iac
    in DeclDLVar vcls dynvar $ map mkBeforeDynvar vis
dlvr2item (iac,DynamicAbsSet)
  = let (vcls,dynvar) = v2cdyn $ iac2var iac
    in DeclASet vcls dynvar 
-- NYI:
-- DynamicSet vis lvis expand len
-- DynamicAbsList
dlvr2item iacdlvr = error ("NYI: dlvr2item "++show iacdlvr)

mkBeforeDynvar :: Identifier -> DynVar
mkBeforeDynvar (Identifier i _) = idwhen2dynvar i Before
\end{code}

\subsubsection{Laws to Items}

\begin{code}
law2Item :: Law -> [Item]
-- we only put axioms into .utp files
law2Item ((nm,(Assertion tm sc)),Axiom) 
  = [ Law LAxiom
          (idwhen2dynvar nm Static) 
          (term2trm tm) 
          (sidecond2scond sc) ]
prov2lawtype _ = []
\end{code}

\subsubsection{Conjectures to Items}

\begin{code}
nmdassn2Item :: NmdAssertion -> Item
nmdassn2Item (nm,(Assertion tm sc)) 
  = Conj (idwhen2dynvar nm Static) 
         (term2trm tm) 
         (sidecond2scond sc)
\end{code}

\newpage
\subsection{Trm to Term}

Missing: known variable data.

Also missing - default declarations for common variables
(e.g., ``P'' is typically a static predicate variable).

\begin{code}
trm2term :: MonadFail mf => Context -> Trm -> mf Term
\end{code}

Values

\begin{code}
trm2term _ TTrue     =  return $ Val bool $ Boolean True
trm2term _ TFalse    =  return $ Val bool $ Boolean False
trm2term _ (EInt i)  =  return $ Val int  $ Integer i
\end{code}

Variables

\begin{code}
trm2term ctxt (TmVar dv) = return $ jVar typ $ Vbl id vc vw
  where 
    (id,vw) = dynvar2idwhen dv
    vc = determineClass ctxt id vw
    typ = determineType ctxt id vw
\end{code}

Operators/Constants

\begin{code}
trm2term ctxt (PEqv trm1 trm2) = binop2term ctxt (===) trm1 trm2
trm2term ctxt (PImpl trm1 trm2) = binop2term ctxt (==>) trm1 trm2
trm2term ctxt (POr trm1 trm2) = binop2term ctxt (\/) trm1 trm2
trm2term ctxt (PAnd trm1 trm2) = binop2term ctxt (/\) trm1 trm2
trm2term ctxt (Eql trm1 trm2) = binop2term ctxt isEqualTo trm1 trm2
--trm2term ctxt (NE trm1 trm2) = binop2term ctxt op trm1 trm2
--trm2term ctxt (Lt trm1 trm2) = binop2term ctxt op trm1 trm2
--trm2term ctxt (LE trm1 trm2) = binop2term ctxt op trm1 trm2
--trm2term ctxt (Gt trm1 trm2) = binop2term ctxt op trm1 trm2
--trm2term ctxt (GE trm1 trm2) = binop2term ctxt op trm1 trm2
trm2term ctxt (LCat trm1 trm2) = binop2term ctxt cat trm1 trm2
trm2term ctxt (LCons trm1 trm2) = binop2term ctxt cons trm1 trm2
trm2term ctxt (EAdd trm1 trm2) = binop2term ctxt add trm1 trm2
trm2term ctxt (EMinus trm1 trm2) = binop2term ctxt sub trm1 trm2
trm2term ctxt (EMul trm1 trm2) = binop2term ctxt mul trm1 trm2
trm2term ctxt (EDiv trm1 trm2) = binop2term ctxt idiv trm1 trm2
trm2term ctxt (EMod trm1 trm2) = binop2term ctxt imod trm1 trm2
--trm2term ctxt (PNot trm) 
--trm2term ctxt ENeg trm
--trm2term ctxt ENil
\end{code}

Constructors

\begin{code}
trm2term ctxt@(dflts,vt) (TCons dv trms) = do
  let  (id,vw) = dynvar2idwhen dv
  let sbbl = lkpSubable (Vbl id ObsV Static) vt
  terms <- sequence $ map (trm2term ctxt) trms 
  return $ Cons arbpred (sbbl==SB) id terms
\end{code}

Binders

\begin{code}
trm2term ctxt (TBndSet binder bvars trm) = do
  let  (id,vw) = dynvar2idwhen binder
  let gvars = map (gvar2genvar ctxt) bvars
  term <- trm2term ctxt trm
  bnd arbpred id (S.fromList gvars) term
trm2term ctxt (TBndLst binder bvars trm) = do
  let  (id,vw) = dynvar2idwhen binder
  let gvars = map (gvar2genvar ctxt) bvars
  term <- trm2term ctxt trm
  lam arbpred id gvars term
trm2term ctxt (TClose closer trm) = do
  let  (id,_) = dynvar2idwhen closer
  term <- trm2term ctxt trm
  return $ Cls id term
\end{code}

Substitution

\begin{code}
trm2term ctxt (TSubV trm trms tdvs) =  mkSubst ctxt trm trms tdvs [] []
trm2term ctxt (TSubLV trm rdlvs tdlvs)   
  =  mkSubst ctxt trm [] [] rdlvs tdlvs
trm2term ctxt (TSubst trm trms tdvs rdlvs tdlvs)  
  =  mkSubst ctxt trm trms tdvs rdlvs tdlvs
\end{code}

Iteration

\begin{code}
trm2term ctxt (TIter mrg fun dlvs) = do
  let (mrgid,_) = dynvar2idwhen mrg
  let (funid,_) = dynvar2idwhen fun
  let lvs = map (liv ctxt . dynvar2idwhen) dlvs
  return $ Iter arbpred False mrgid False funid lvs
 where 
   liv :: Context -> (Identifier,VarWhen) -> ListVar
   liv ctxt (id,vw) = 
     let vc = determineClass ctxt id vw
     in  LVbl (Vbl id vc vw) [] []
\end{code}


Not yet implemented!

\begin{code}
trm2term _ trm = fail ("trm2term nyfi\n"++show trm)
\end{code}

\newpage
\subsubsection{Determine Class}

We can get identifier and temporality.
To determine class, we need to search the variable data table,
by working through the different classes 
and searching all three var-table mappings.
\begin{code}
determineClass :: Context -> Identifier -> VarWhen -> VarClass
determineClass (dflts,vt) id vw
  | ifIsVarClass  ObsV   =  ObsV
  | ifIsVarClass  ExprV  =  ExprV
  | ifIsVarClass  PredV  =  PredV
  | ifIsLVarClass ObsV   =  ObsV
  | ifIsLVarClass ExprV  =  ExprV
  | ifIsLVarClass PredV  =  PredV
  | otherwise        
    =  case M.lookup (idName id) dflts of
         Nothing  ->  ObsV  
         Just (_,vc,_)  ->  vc  
  where
   ifIsVarClass  vc  =  lookupVarTable vt (Vbl id vc vw)  /= UnknownVar
   ifIsLVarClass vc  =  lookupLVarTable vt (Vbl id vc vw) /= UnknownListVar
\end{code}

\subsubsection{Determine Type}


\begin{code}
determineType :: Context -> Identifier -> VarWhen -> Type
determineType (dflts,vt) id vw
  = case seekType vt id vw of
      Just typ -> typ
      Nothing  ->
        case M.lookup (idName id) dflts of
          Nothing         ->  ArbType
          Just (typ,_,_)  ->  typ
\end{code}

\subsubsection{Binary Operation to Term}

\begin{code}
binop2term :: MonadFail m 
           => Context -> (Term -> Term -> Term) -> Trm -> Trm -> m Term
binop2term ctxt op trm1 trm2 = do
  term1 <- trm2term ctxt trm1
  term2 <- trm2term ctxt trm2
  return (term1 `op` term2)
\end{code}

\subsubsection{Determine Substitutability}

\begin{code}
lkpSubable :: Variable -> VarTable -> SBBL
lkpSubable v vt
  = case lookupVarTable vt v of
      (KnownVar _ subable)  ->  msubable2sbbl subable
      _                     ->  Na
\end{code}

\subsubsection{Substitutions}

\begin{code}
mkSubst :: MonadFail m
        => Context -> Trm -> [Trm] -> [DynVar] -> [DynVar] -> [DynVar] 
        -> m Term
mkSubst ctxt trm trms tdvs rdlvs tdlvs = do
  term   <- trm2term ctxt trm
  terms  <- sequence $ map (trm2term ctxt) trms
  let tvars  = map (dynvar2stdvar ctxt) tdvs
  let rlvars = map (dynvar2lstvar ctxt) rdlvs
  let tlvars = map (dynvar2lstvar ctxt) tdlvs
  return $ Sub arbpred term $ xSubstn (zip tvars terms) (zip tlvars rlvars)
\end{code}
Note the lack of error checking!!!

\subsection{Term to Trm}

\begin{code}
term2trm :: Term -> Trm
term2trm (Val _ (Boolean True)) = TTrue
term2trm (Val _ (Boolean False)) = TFalse
term2trm (Val _ (Integer i)) = EInt i
term2trm (Var _ (Vbl (Identifier i _) vc vw)) 
  = TmVar (idwhen2dynvar i vw)
term2trm (Cons typ sb n ts) = cons2trm sb n ts
term2trm (Bnd  typ (Identifier n _) vs tm)
  = TBndSet (idwhen2dynvar n Static) 
            (map genvar2gvar $ S.toList vs)
            (term2trm tm)
term2trm (Lam  typ (Identifier n _) vl tm)
  = TBndLst (idwhen2dynvar n Static) 
            (map genvar2gvar vl)
            (term2trm tm)
term2trm (Cls (Identifier n _) tm) 
  = TClose (idwhen2dynvar n Static) (term2trm tm)
term2trm (Sub typ tm (Substn fvs lvs)) 
  = subs2trm tm (S.toList fvs) (S.toList lvs)
term2trm (Iter typ 
               sa (Identifier na _) 
               si (Identifier ni _) 
               lvs)
  = TIter (idwhen2dynvar na Static) 
          (idwhen2dynvar ni Static)
          (map lvar2dynvar lvs)
-- term2trm (VTyp typ v)
term2trm tm = error ("NYI: term2trm "++show tm)

lvar2dynvar (LVbl (Vbl (Identifier i _) vc vw) _ _) 
  = idwhen2dynvar i vw

cons2trm :: Subable -> Identifier -> [Term] -> Trm
-- we ignore subable now but it should be added to TCons
cons2trm sb (Identifier i _) [tm1,tm2]
  | i == "eqv"  =  PEqv   trm1 trm2
  | i == "imp"  =  PImpl  trm1 trm2
  | i == "or"   =  POr    trm1 trm2
  | i == "and"  =  PAnd   trm1 trm2
  | i == "eq"   =  Eql    trm1 trm2
  | i == "ne"   =  NE     trm1 trm2
  | i == "lt"   =  Lt     trm1 trm2
  | i == "le"   =  LE     trm1 trm2
  | i == "gt"   =  Gt     trm1 trm2
  | i == "ge"   =  GE     trm1 trm2
  | i == "cat"  =  LCat   trm1 trm2
  | i == "cons" =  LCons  trm1 trm2
  | i == "add"  =  EAdd   trm1 trm2
  | i == "sub"  =  EMinus trm1 trm2
  | i == "mul"  =  EMul   trm1 trm2
  | i == "div"  =  EDiv   trm1 trm2
  | i == "mod"  =  EMod   trm1 trm2
  where trm1 = term2trm tm1 ; trm2 = term2trm tm2    
cons2trm sb (Identifier i _) ts
  | i == "eqv" = balance PEqv trms
  | otherwise  =  TCons (idwhen2dynvar i Static) trms
  where trms =  map term2trm ts

balance rel [] = TmVar (DynVar "zero_eqv")
balance rel [trm]  =  trm
balance rel [trm1,trm2] = rel trm1 trm2
balance rel trms = rel (balance rel before) (balance rel after)
  where 
    (before,after) = splitAt ((length trms `div` 2)+1) trms

subs2trm :: Term -> [(Variable,Term)] -> [(ListVar,ListVar)] ->  Trm
subs2trm tm vts lvlvs
  | null vts    =  TSubLV trm rldyn tldyn 
  | null lvlvs  =  TSubV  trm rtdyn tvdyn
  | otherwise   =  TSubst trm rtdyn tvdyn rldyn tldyn
  where
    (tv,rt)   = unzip vts
    (tlv,rlv) = unzip lvlvs
    trm       = term2trm tm
    tvdyn     = map stdvar2dynvar tv
    rtdyn     = map term2trm rt
    rldyn     = map lstvar2dynvar rlv
    tldyn     = map lstvar2dynvar tlv
\end{code}

\subsection{Typ to Type}

At present the only recognised given types and type-constructors are:

\begin{tabular}{lc}
   $\Bool$  & \h{"B"}
\\ $\Int$   & \h{"Z"}
\\ $\Nat$   & \h{"N"}
\\ $\power$ & \h{"P"}
\\ $\star$  & \h{"*"}
\end{tabular}
\begin{code}
typ2type :: Typ -> Type
typ2type TArb                    =  ArbType
typ2type TBot                    =  BottomType
typ2type (TVbl (DynVar dv))      =  mkTypVar dv
typ2type (TProd (DynVar dv) [])  =  mkTypVar dv
typ2type (TProd (DynVar dv) ts)  =  TypeCons (jId dv) (map typ2type ts)
typ2type (TRec (DynVar dv) fs)   =  TypeCons (jId dv) (map typ2type fs)
typ2type (TFun t1 t2)            =  FunType (typ2type t1) (typ2type t2)
mkTypVar dv
  | dv `elem` givens             =  GivenType $ jId dv
  | otherwise                    =  TypeVar $ jId dv
  where givens = ["B","N","P","Z","*"]
\end{code}

\subsection{Type to Typ}

\begin{code}
type2typ :: Type -> Typ
type2typ ArbType = TArb
type2typ BottomType = TBot
type2typ (GivenType (Identifier i _)) = TVbl $ idwhen2dynvar i Static
type2typ (TypeVar (Identifier i _)) = TVbl $ idwhen2dynvar i Static
type2typ (FunType td tr) = TFun (type2typ td) (type2typ tr)
type2typ (TypeCons (Identifier i _) ts) 
 = TProd (idwhen2dynvar i Static) (map type2typ ts)
-- type2typ (AlgType i fs)
--  = TRec (idwhen2dynvar i Static) (map type2typ fs)
type2typ typ = error ("NYFI: type2typ "++show typ)
\end{code}

\subsection{SCond to SideCond}

\begin{code}
scond2sidecond :: MonadFail mf => Context -> SCond -> mf SideCond
scond2sidecond _ SCnone = return scTrue
scond2sidecond ctxt (SCVSCs vsconds) 
  = scond2sidecond ctxt (SCFull vsconds $ VSet [])
scond2sidecond ctxt (SCFresh vrset)
  = scond2sidecond ctxt (SCFull [] vrset)
scond2sidecond ctxt (SCFull vsconds (VSet gvars)) = do
  let vscs  = concat $ map (vscond2varsidecond ctxt) vsconds
  let fvs = S.fromList $ map (gvar2genvar ctxt) gvars
  mkSideCond vscs fvs
\end{code}

\subsubsection{VSCond to VarSideCond}

\begin{code}
vscond2varsidecond :: Context -> VSCond -> [VSetPred]
vscond2varsidecond ctxt (VSCDisj gv gvs)  = vscond2VSC ctxt disjfrom gv gvs
vscond2varsidecond ctxt (VSCCovBy gv gvs) = vscond2VSC ctxt coveredby gv gvs
vscond2varsidecond ctxt (VSCDynCov gv gvs) 
                                         = vscond2VSC ctxt dyncovered gv gvs

vscond2VSC :: Context -> (GenVar -> VarSet -> VSetPred)
           -> GVar ->  VrSet -> [VSetPred]
vscond2VSC ctxt op gv (VSet gvs)
  = [gvar2genvar ctxt gv `op` (S.fromList $ map (gvar2genvar ctxt) gvs)]
\end{code}

\subsection{SideCond to SCond}

\begin{code}
sidecond2scond :: SideCond -> SCond
sidecond2scond (SCD [] fvs)
  | S.null fvs  =  SCnone
  | otherwise   =  SCFresh $ VSet $ map genvar2gvar $ S.toList fvs
sidecond2scond (SCD vscs fvs)
  | S.null fvs  =  SCVSCs $ map varsidecond2vscond vscs
  | otherwise   =  SCFull (map varsidecond2vscond vscs)
                          (VSet $ map genvar2gvar $ S.toList fvs)

varsidecond2vscond :: VSetPred -> VSCond
varsidecond2vscond (VSDisj gv vsD)
  = VSCDisj (genvar2gvar gv) (VSet $ map genvar2gvar $ S.toList vsD)
varsidecond2vscond (VSSub gv vsD)
  = VSCCovBy (genvar2gvar gv) (VSet $ map genvar2gvar $ S.toList vsD)
varsidecond2vscond (VSSubD gv vsD)
  = VSCDynCov (genvar2gvar gv) (VSet $ map genvar2gvar $ S.toList vsD)
varsidecond2vscond vsp 
  = error ("varsidecond2vscond "++show vsp++"needs rework")

mkDisj :: GenVar -> VarSet -> [VSCond]
mkDisj gv vsD
  =  [VSCDisj (genvar2gvar gv) (varset2vset vsD) ]

mkCovby :: GenVar -> VarSet -> [VSCond]
mkCovby gv vsC  
  =  [VSCCovBy (genvar2gvar gv) (varset2vset vsC) ]

mkDynCov :: GenVar -> VarSet -> [VSCond]
mkDynCov gv vsCd  
  =  [VSCDynCov (genvar2gvar gv) (varset2vset vsCd) ]

varset2vset :: VarSet -> VrSet
varset2vset vs = VSet $ map genvar2gvar $ S.toList vs
\end{code}

\subsection{DynVar to GenVar}

\begin{code}
dynvar2stdvar :: Context -> DynVar -> Variable
dynvar2stdvar ctxt dyn = Vbl id vc vw where
  (id,vw) = dynvar2idwhen dyn
  vc = determineClass ctxt id vw
\end{code}

\begin{code}
dynvar2lstvar :: Context -> DynVar -> ListVar
dynvar2lstvar ctxt dyn = LVbl (dynvar2stdvar ctxt dyn) [] []
\end{code}

\begin{code}
gvar2genvar :: Context -> GVar -> GenVar
gvar2genvar ctxt (SVar dyn) = StdVar $ dynvar2stdvar ctxt dyn
gvar2genvar ctxt (LVar dyn) = LstVar $ dynvar2lstvar ctxt dyn
\end{code}

\subsection{GenVar to DynVar}

\begin{code}
genvar2gvar :: GenVar -> GVar
genvar2gvar (StdVar v)   =  SVar $ stdvar2dynvar  v
genvar2gvar (LstVar lv)  =  LVar $ lstvar2dynvar lv
\end{code}

\begin{code}
lstvar2dynvar :: ListVar -> DynVar
lstvar2dynvar (LVbl v [] []) = stdvar2dynvar v
lstvar2dynvar lvar 
  = error ("NYI: cannot handle listvar 'less' lists: "++show lvar)
\end{code}

\begin{code}
stdvar2dynvar :: Variable -> DynVar
stdvar2dynvar (Vbl (Identifier i _) _ vw) = idwhen2dynvar i vw
\end{code}

\begin{code}
genvar2dynvar :: GenVar -> DynVar
genvar2dynvar (StdVar v)   =  stdvar2dynvar  v
genvar2dynvar (LstVar lv)  =  lstvar2dynvar lv
\end{code}

\begin{code}
varclass2vclass :: VarClass -> VClass
varclass2vclass ObsV  = VarObs
varclass2vclass ExprV = VarExp
varclass2vclass PredV = VarPred
\end{code}

\newpage
\section{Comparisons}

It helps to be able to compare a theory just parsed from a UTP file (LOADED)
with the installed theory (CURRENT). 
Ideally these should be identical, 
modulo the fact that some conjectures in the installed theory 
may have been proven, assumed, or deemed to be suspect.

\subsection{Compare Theories}

We are going to compare an Current theory with a Loaded theory:
\begin{code}
compareIPTheories :: [VarTable] -> Theory -> Theory ->  String
compareIPTheories vts iTheory pTheory
  | iName == pName  =  compIPDeps ivts pvts [] iTheory pTheory
  | otherwise = unlines'  [ "Theory names differ!"
                          , "  current name is "++iName
                          , "  loaded name is  "++pName
                          , "EXITING now" ]
  where 
    iName = thName iTheory ; pName = thName pTheory
    ivts = known iTheory : vts 
    pvts = known pTheory : (vts ++ [default2vartable initialDefaults])
\end{code}

\subsection{Compare Dependencies}

Names are the same, so next we check dependencies,
but also start accumulating discrepancy reports:
\begin{code}
compIPDeps :: [VarTable] -> [VarTable] -> [String] 
           -> Theory -> Theory ->  String
compIPDeps ivts pvts sffid iTheory pTheory
  | iDeps == pDeps 
      = compIPVarTables ivts pvts (matched++sffid)  iTheory pTheory
  | otherwise      
      = compIPVarTables ivts pvts (mismatch++sffid) iTheory pTheory
  where
    iDeps = thDeps iTheory ; pDeps = thDeps pTheory
    matched = [ "", "Dependencies match OK." ]
    mismatch 
      = [ "Current deps. not in Loaded : "++ndisplay (iDeps \\ pDeps)
        , "Loaded deps. not in Current : "++ndisplay (pDeps \\ iDeps) 
        , "Dependencies differ!", "" ]

ndisplay = intercalate " "
\end{code}

\newpage
\subsection{Compare Variable Tables}

Here we work through the standard and list variables 
in the parsed \h{VarTable}
comparing them against those in the installed version.
We don't compare the \h{VarData} names as they are not present in .utp files,
and are set equal to the theory name when the theory is built.
\begin{code}
compIPVarTables :: [VarTable] -> [VarTable] -> [String] 
                -> Theory -> Theory -> String
compIPVarTables ivts pvts sffid iTheory pTheory
  =  let
       vtErrors = checkVTVars  (vTable pKnown)  (vTable iKnown)
       stErrors = checkSTLVars (lvTable pKnown) (lvTable iKnown)
       dtErrors = checkDTLVars (dvTable pKnown) (dvTable iKnown)
       errors = dtErrors ++ stErrors ++ vtErrors 
       report = if null errors 
                then [ "", "Variable Tables match OK." ]
                else errors ++ [ "Variable Tables differ!" ]
     -- in compIPConjectures ivts pvts (report++sffid) iTheory pTheory
     in compIPLaws ivts pvts (report++sffid) iTheory pTheory
  where iKnown = known iTheory ; pKnown = known pTheory

checkVTVars :: VarRoleMap -> VarRoleMap -> [String]
checkVTVars pvTable ivTable 
  =    errorReport (not $ null pvs_less_ivs) 
         [trVList $ map StdVar pvs_less_ivs,"Loaded vars not in Current:"]
    ++ errorReport (not $ null ivs_less_pvs)
         [trVList $ map StdVar ivs_less_pvs,"Current vars not in Loaded:"]
    ++ errorReport (not $ null bothMM) 
         [intercalate "\n" $ map showVdiff bothMM,"Differing var entries"]
  where 
    pvs = M.keys pvTable ; ivs = M.keys ivTable
    pvs_less_ivs = pvs \\ ivs 
    ivs_less_pvs = ivs \\ pvs
    both = pvs `intersect` ivs
    bothMM = checkMaps pvTable ivTable both
    showVdiff (var,vmr1,vmr2)
      = trVar var 
        ++ ":\n  Loaded  = "++trVarMatchRole vmr1
        ++  "\n  Current = "++trVarMatchRole vmr2

checkSTLVars :: LVarRoleMap -> LVarRoleMap -> [String]
checkSTLVars plvTable ilvTable 
  =    errorReport (not $ null pvs_less_ivs)
         [trVList $ map StdVar pvs_less_ivs,"Loaded vars not Current:"]
    ++ errorReport (not $ null ivs_less_pvs)
         [trVList $ map StdVar ivs_less_pvs,"Current vars not Loaded:"]
    ++ errorReport (not $ null bothMM) 
         [ intercalate "\n" $ 
                 map showLVdiff bothMM,"Differing lstvar entries" ]
  where 
    pvs = M.keys plvTable ; ivs = M.keys ilvTable
    pvs_less_ivs = pvs \\ ivs 
    ivs_less_pvs = ivs \\ pvs
    both = pvs `intersect` ivs
    bothMM = checkMaps plvTable ilvTable both
    showLVdiff (var,lvmr1,lvmr2)
      = trVar var 
        ++ ":\n  Loaded  = "++trLstVarMatchRole lvmr1
        ++  "\n  Current = "++trLstVarMatchRole lvmr2

checkDTLVars :: DVarRoleMap -> DVarRoleMap -> [String]
checkDTLVars pdvTable idvTable 
  =    errorReport (not $ null pvs_less_ivs)
         [trVList $ map (StdVar . iac2var) pvs_less_ivs,"Loaded vars not Current:"]
    ++ errorReport (not $ null ivs_less_pvs)
         [trVList $ map (StdVar . iac2var) ivs_less_pvs,"Current vars not Loaded:"]
    ++ errorReport (not $ null bothMM) 
         [ intercalate "\n" $ 
                 map showLVdiff bothMM,"Differing dynvar entries" ]
  where 
    pvs = M.keys pdvTable ; ivs = M.keys idvTable
    -- pvs = map iac2var pics ; ivs = map iac2var iics
    pvs_less_ivs = pvs \\ ivs 
    ivs_less_pvs = ivs \\ pvs
    both = pvs `intersect` ivs
    bothMM = checkMaps pdvTable idvTable both
    showLVdiff (iac,dvmr1,dvmr2)
      = show iac 
        ++ ":\n  Loaded  = "++show dvmr1
        ++  "\n  Current = "++show dvmr2
\end{code}

\newpage
\subsection{Compare Laws}

Here we work through the parsed laws,
comparing them against the installed laws and (eventually) conjectures.
\begin{code}
compIPLaws :: [VarTable] -> [VarTable] -> [String] 
           -> Theory -> Theory -> String
compIPLaws ivts pvts sffid iTheory pTheory
  = compIPConjectures ivts pvts scannedLaws iTheory pTheory
  -- = compFinish (scanLaws ivts pvts sffid pLws iLws iCjs)
  -- = compIPLaws ivts pvts scannedConjs iTheory pTheory
  where 
    pLws = sort $ laws  pTheory
    iLws = sort $ laws  iTheory
    iCjs = sort $ conjs iTheory
    -- scannedConjs = scanConjs ivts pvts sffid pCjs iCjs iLws
    scannedLaws = scanLaws ivts pvts sffid pLws iLws iCjs

scanLaws :: [VarTable] -> [VarTable] 
         -> [String]        -- reports so far
         -> [Law]           -- Loaded laws
         -> [Law]           -- Current laws
         -> [NmdAssertion]  -- Current conjectures 
         -> [String]        -- updated reports
scanLaws ivts pvts stroper [] iLws _
  | null iLws  =  stroper
  | otherwise 
      = ( ("Current laws not in loaded: "++ndisplay (map (fst .fst) iLws))
          : stroper )
scanLaws ivts pvts stroper pLws@(((pnm,_),_):_) iLws iCjs
  = scanLaws' ivts pvts stroper pLws 
              (seek (fst . fst) pnm iLws) (seek fst pnm iCjs)
\end{code}

\begin{code}
scanLaws' :: [VarTable] -> [VarTable] 
          -> [String]        -- reports so far
          -> [Law]           -- Loaded laws
          -> [Law]           -- Current laws
          -> [NmdAssertion]  -- Current conjectures 
          -> [String]        -- updated reports

-- scanLaws' preconditions :
-- pLws@ [(pnm,_):_]  -- not null
-- iLws@ [(ilnm,_):_] -- if not null , then ilnm >= pnm
-- iCjs@ [(icnm,_):_] -- if not null , then icnm >= pnm

-- 1. both Current empty
scanLaws' ivts pvts stroper pLws [] []
  | null pLws  =  stroper
  | otherwise
      = ( ("Loaded laws not in Current:: "++ndisplay (map (fst . fst) pLws))
          :stroper )

-- 2. Current conjectures empty
scanLaws' ivts pvts stroper pLws@(((pnm,passn),_):pLws')
                      iLws@(((ilnm,ilassn),_):iLws')  -- ilnm >= pnm
                      []
  | pnm /= ilnm
      = scanLaws ivts pvts 
         (("Loaded law not in Current"++pnm):stroper) pLws' iLws []
  | passn /= ilassn
      = scanLaws ivts pvts 
          ( foundBoth ("Laws differ ("++pnm++")")
            passn ilassn ++ stroper ) 
          pLws' iLws' []
  | otherwise = scanLaws ivts pvts stroper pLws' iLws' []

-- 3. Current laws empty
scanLaws' ivts pvts stroper pLws@(((pnm,passn),_):pLws')
                  []
                  iCjs@((icnm,icassn):iCjs')   -- icnm >= pnm
  | pnm /= icnm
      = scanLaws ivts pvts 
         (("Loaded laws not in Current "++pnm):stroper) pLws' [] iCjs'
  | passn /= icassn
      = scanLaws ivts pvts 
           ( foundBoth 
               ("Loaded Law and Current Conjecture differ ("++pnm++")")
               passn icassn ++ stroper ) 
          pLws' [] iCjs'
  | otherwise = scanLaws ivts pvts stroper pLws' [] iCjs'

-- 4. both Current present
-- we would not expect icnm == ilnm -- this is a serious issue
scanLaws' ivts pvts stroper pLws@(((pnm,passn),_):pLws')
                  iLws@(((ilnm,ilassn),_):iLws')  -- ilnm >= pnm
                  iCjs@((icnm,icassn):iCjs')    -- icnm >= pnm
  | icnm == ilnm
     = ( ("Same Name '"++ilnm++"' in Current law and conjecture!")
         : "*** Current Theory may be broken ***"
         : stroper )
  | pnm == ilnm -- icnm > pnm
     = scanLaws ivts pvts 
         ( foundBoth ("Laws differ ("++pnm++")") 
                      passn ilassn ++ stroper )  
         pLws' iLws' iCjs
  | pnm == icnm -- ilnm > pnm
     = scanLaws ivts pvts 
         ( foundBoth 
             ("Loaded Law and Current Conjecture differ ("++pnm++")") 
             passn icassn 
           ++ stroper )  
         pLws' iLws iCjs'
  | otherwise = scanLaws ivts pvts stroper pLws' iLws' iCjs'
\end{code}

\newpage
\subsection{Compare Conjectures}

Here we work through the parsed conjectures,
comparing them against the installed conjectures and (eventually) laws.
\begin{code}
compIPConjectures :: [VarTable] -> [VarTable] -> [String] 
                  -> Theory -> Theory -> String
compIPConjectures ivts pvts sffid iTheory pTheory
--   = compFinish (scanLaws ivts pvts sffid pLws iLws iCjs)
  -- = compIPLaws ivts pvts scannedConjs iTheory pTheory
  = compFinish (scanConjs ivts pvts sffid pCjs iCjs iLws)
  where 
    pCjs = sort $ conjs pTheory
    iCjs = sort $ conjs iTheory
    iLws = sort $ laws  iTheory
    -- scannedConjs = scanConjs ivts pvts sffid pCjs iCjs iLws

scanConjs ::  [VarTable] -> [VarTable]
          ->  [String]        -- reports already generated
          ->  [NmdAssertion]  -- Loaded conjectures
          ->  [NmdAssertion]  -- Current conjectures
          ->  [Law]           -- Current laws
          ->  [String]        -- updated reports
scanConjs ivts pvts stroper [] iCjs _ 
  | null iCjs  =  stroper
  | otherwise 
     = ( ("Current conjectures not in Loaded: "++ndisplay (map fst iCjs)) 
         : stroper )
scanConjs ivts pvts stroper pCjs@((pnm,_):_) iCjs iLws
  = scanConjs' ivts pvts stroper pCjs 
               (seek fst pnm iCjs) (seek (fst . fst) pnm iLws)
\end{code}

\begin{code}
scanConjs'  ::  [VarTable] -> [VarTable]
            ->  [String]        -- reports already generated
            ->  [NmdAssertion]  -- Loaded conjectures
            ->  [NmdAssertion]  -- Current conjectures
            ->  [Law]           -- Current laws
            ->  [String]        -- updated reports

-- scanConjs' preconditions:
--     pCjs@[(pnm,_):_]   -- not null
--     iCjs@[(icnm,_):_]  -- if not null, then icnm >= pnm
--     iLws@[(ilnm,_):_]  -- if not null, then ilnm >= pnm

-- 1. both Current empty
scanConjs' ivts pvts stroper pCjs [] []
  | null pCjs   =  stroper
  | otherwise  
      = ( ("Loaded conjectures not in Current: "++ndisplay (map fst pCjs))
          :stroper )

-- 2. Current laws empty
scanConjs' ivts pvts stroper pCjs@((pnm,passn):pCjs') 
                       iCjs@((icnm,icassn):iCjs') -- icnm >= pnm
                       []
  | pnm /= icnm  
      = scanConjs ivts pvts 
          (("Loaded conjecture not in Current:"++pnm):stroper) pCjs' iCjs []
  | passn /= icassn
      = scanConjs ivts pvts
          ( foundBoth 
              ("Conjectures differ:"++pnm)
              passn icassn ++ stroper ) 
          pCjs' iCjs' []
  | otherwise = scanConjs ivts pvts stroper pCjs' iCjs' []

-- 3. Current conjectures empty
scanConjs' ivts pvts stroper pCjs@((pnm,passn@(Assertion pterm psc)):pCjs') 
                   [] 
                   iLws@(((ilnm,ilassn),prv):iLws') -- ilnm >= pnm
  | pnm /= ilnm  
     = scanConjs ivts pvts
         (("Loaded conjecture not in Current:"++pnm):stroper) pCjs' [] iLws
  | passnt /= ilassn
     = scanConjs ivts pvts
         ( foundBoth 
             ("Loaded Conjecture and Current law differ ("++pnm++")") 
             passnt ilassn ++ stroper ) 
         pCjs' [] iLws'
  | otherwise = scanConjs ivts pvts stroper pCjs' [] iLws'
  where
    (passnt,_) = mkTypedAsn pvts pterm psc

-- 4. both Current present
-- we would not expect icnm == ilnm -- this is a serious issue
scanConjs' ivts pvts stroper pCjs@((pnm,passn):pCjs')
                       iCjs@((icnm,icassn):iCjs')       -- icnm >= pnm
                       iLws@(((ilnm,ilassn),prv):iLws') -- ilnm >= pnm
  | icnm == ilnm
     =  ( ("Same Name '"++ilnm++"' in Current conjecture and law!")
          : "*** Current Theory may be broken ***"
          : stroper )
  | pnm == icnm  -- ilnm > pnm
     = scanConjs ivts pvts 
        ( foundBoth ("Conjectures differ ("++pnm++")") 
                    passn icassn ++ stroper )  
        pCjs' iCjs' iLws
  | pnm == ilnm -- icnm > pnm
     = scanConjs ivts pvts
         ( foundBoth 
             ("Loaded Conjecture and Current Law differ ("++pnm++")") 
             passn ilassn 
           ++ stroper )
         pCjs' iCjs iLws'
  | otherwise = scanConjs ivts pvts stroper pCjs' iCjs' iLws'
\end{code}

This compares two assertions, one current, one just loaded,
and flags them if they are different.
\begin{code}
foundBoth :: String -> Assertion -> Assertion -> [String]
-- i=(currently-)installed, p=(just-)parsed
foundBoth header pAssn iAssn
  = case termDifference iTerm pTerm of  
    Nothing -> 
      if pSC == iSC then []
      else [ "    Loaded  side-cond: " ++ trSideCond pSC
           , "    Current side-cond: " ++ trSideCond iSC
           , "  Side-Condition Difference:"
           , header
           ]
    Just (path,DiffTypes itype ptype) ->
      [ "    Loaded  type: "++trType ptype
      , "    Current type: "++trType itype
      , "  Types Differ @ " ++ show path
      , header
      ]
    Just (path,DiffTerms iterm pterm) ->
      [ "    Loaded  term: "++trTerm 0 pterm
      , "    Current term: "++trTerm 0 iterm
      , "  Terms Differ @ " ++ show path
      , header
      ]
    Just (path,DiffStdVs ivar pvar) ->
      [ "    Loaded  variable: "++trVar pvar++" - "++show pvar
      , "    Current variable: "++trVar ivar++" - "++show ivar
      , "  Variables Differ @ " ++ show path
      , header
      ]
    Just (path,DiffLstVs ilvar plvar) ->
      [ "    Loaded  list-variable: "++trLVar plvar++" - "++show plvar
      , "    Current list-variable: "++trLVar ilvar++" - "++show ilvar
      , "  Variables Differ @ " ++ show path
      , header
      ]
  where 
    (pTerm,pSC) = unwrapASN pAssn ; (iTerm,iSC) = unwrapASN iAssn 

showtypes term 
 = filter (not .isSpace) $ intercalate "," $ map trType $ termtypes term
\end{code}


\subsection{Finish}


\begin{code}
compFinish :: [String] -> String
compFinish sffid 
  = unlines' 
     $ reverse ("Current vs. Parse Theory check complete.":"":sffid)
\end{code}

\section{Generic Comparison Code}

\subsection{Seeking}

Looking for the first component in an ordered list greater that or equal to a specified target, where order is determined by a sub-component.
\begin{code}
-- expects xs to be ordered
seek :: Ord a => (as -> a) -> a -> [as] -> [as]
seek get nm [] = []
seek get nm xs@(x:xs')
  | nm > get x  =  seek get nm xs'
  | otherwise   =  xs  -- hd xs (if it exists) is >= nm
\end{code}

\subsection{Anomaly Reporting}

This takes a boolean parameter that when true indicates a mismatch of some 
kind between installed and parsed theories.
It simplifies generating reports that have a heading plus a list of errors.
\begin{code}
errorReport :: Bool -> [String] -> [String] -- mismatch report
errorReport True  strs = strs
errorReport False strs = []
\end{code}

\subsection{Comparing Map Entries}

This is intended used with keys that are common to both maps.
\begin{code}
checkMaps :: (Ord a, Eq c) => Map a c -> Map a c -> [a] -> [(a, c, c)]
checkMaps map1 map2 keys = concat $ map (checkEntries map1 map2) keys

checkEntries :: (Ord a, Eq c) => Map a c -> Map a c -> a -> [(a, c, c)]
checkEntries map1 map2 key
  = case (lkp1,lkp2) of
      (Just elem1,Just elem2) ->
        if elem1 == elem2 
        then []
        else [(key,elem1,elem2)]
      _ -> []  -- shouldn't happen, but fail silently anyway
  where lkp1 = M.lookup key map1 ; lkp2 = M.lookup key map2
\end{code}