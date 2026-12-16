\chapter{Type Checking and Inference}
\begin{verbatim}
Copyright  Andrew Butterfield (c) 2024

LICENSE: BSD3, see file LICENSE at reasonEq root
\end{verbatim}
\begin{code}
{-# LANGUAGE PatternSynonyms #-}
module Typing ( TypeVariable
              , TypeSubst
              , TypeScheme(..), pattern Scheme
              , TermVariable
              , Env
              , TypeEnv(..)
              , isGenTypeVar
              , typeInference
              , TypeVarMap
              , typeVarEquivalence
              , CanonicalMap
              , TypCmp
              , canoniseTypes
              )
where

import Data.Maybe
import Data.List (nub,singleton,sort)
import Data.Set (Set)
import qualified Data.Set as S
import Data.Map (Map)
import qualified Data.Map as M

import YesBut
import Control (mapsnd)
import LexBase
import Variables
import Types
import AST
import VarData

import StdTypeSignature

import Test.HUnit
import Test.Framework as TF (defaultMain, testGroup, Test)
import Test.Framework.Providers.HUnit (testCase)
--import Test.Framework.Providers.QuickCheck2 (testProperty)

import Debugger
\end{code}

\newpage
\section{Introduction to Typing}

Once we start to deal with predicates that refer to data items such as 
numbers, sets, lists, etc., 
we need typing information to prevent spurious matches
(e.g. $42 = 42 \land 42$ or $\True = \True + 0$).
The plan is that when matching is done
it ensures that the \h{Type} component of the \emph{focus} term 
indicates the correct type.

We implement the W algorithm for type inferencing, 
by adapting a version by Martin Grabm{\"u}ller (MG)
(\url{https://github.com/mgrabmueller}), which is closely based on THIH by Mark P. Jones


\section{Datatypes}

We show the MG abstract syntax and then connect these with our own types.


\subsection{Literals}

From MG:
$$
\begin{array}{l@{\quad}l}
\textbf{data}~Lit & {} = LInt~Integer
\\ & {} \mid ~LBool~Bool
\\ & {} \textbf{deriving}~(Eq,Ord)
\end{array}
$$

From \reasonEq:
$$
\begin{array}{l@{\quad}l} 
\h{data Value} & = \h{Boolean b}
\\ & {} \mid \h{Integer i}
\end{array}
$$

\subsection{Expressions}

From MG:
$$
\begin{array}{l@{\quad}l}
\textbf{data}~Exp & {} = EVar~String
\\ & {} \mid ~ELit~Lit
\\ & {} \mid ~EApp~Exp~Exp
\\ & {} \mid ~EAbs~String~Exp
\\ & {} \mid ~ELet~String~Exp~Exp
\\ & {} \textbf{deriving}~(Eq,Ord)
\end{array}
$$
From \reasonEq: 
$$
\begin{array}{l@{\quad}l} 
\h{data Term} & {} = \h{Var typ v}
\\ & {} \mid ~\h{Val typ k} 
\\ & {} \mid ~\h{Cons typ sb "@" [Term,Term]} 
\\ & {} \mid ~\h{Lam typ "lambda" Term}
\\ & {} \mid ~\dots
\end{array}
$$
We don't have a let-term, but also have the following:
$$
\begin{array}{l@{\quad}l} 
\h{data Term} & {} = \dots
\\ & {} \mid ~\h{Bnd typ n vs Term} 
\\ & {} \mid ~\h{Cls n Term} 
\\ & {} \mid ~\h{Sub typ Term sub}
\\ & {} \mid ~\h{Iter typ sa na si ni lvs}
\\ & {} \mid ~\h{Typ typ}
\end{array}
$$

\subsection{Type Variables}

We represent type-variables with our identifiers:
\begin{code}
type TypeVariable = Identifier
\end{code}

From MG:
$$
\begin{array}{l@{\quad}l}
\textbf{data}~Type & {} = Tvar~String
\\ & {} \mid ~TInt
\\ & {} \mid ~TBool
\\ & {} \mid ~TFun~Type~Type
\\ & {} \textbf{deriving}~(Eq,Ord)
\end{array}
$$

From \reasonEq:
$$
\begin{array}{l@{\quad}l} 
\h{data Type} & = \h{ArbType} 
\\ & {} \mid ~\h{TypeVar Identifier}
\\ & {} \mid ~\h{TypeCons Identifier [Type]}
\\ & {} \mid ~\h{AlgType Identifier [(Identifier,[Type])]}
\\ & {} \mid ~\h{FunType Type Type}
\\ & {} \mid ~\h{GivenType Identifier}
\\ & {} \mid ~\h{BottomType}
\end{array}
$$
Here $TInt$ and $TBool$ are modelled respectively 
by \h{GivenType "Z"} and \h{GivenType "B"}.

For \h{AlgType} (of which \h{TypeCons} is a special case),
we should refer to \url{https://stanford-cs242.github.io/f19/lectures/03-2-algebraic-data-types.html}.


\subsection{Type Schemes}

From MG:
$$
\begin{array}{l@{\quad}l}
\textbf{data}~Scheme & {} = Scheme~[String]~Type
\end{array}
$$

A type-scheme quantifies over type-variables 
($\forall t_1,\dots,t_n \bullet t$).
\begin{code}
data TypeScheme = TypeScheme [TypeVariable] Type deriving Show
pattern Scheme qvars typ = TypeScheme qvars typ
\end{code}


\subsection{Type Substitutions}

A type-substitution is a mapping from type-variables to types.
\begin{code}
type TypeSubst = Map TypeVariable Type
nullSubst :: TypeSubst
nullSubst = M.empty

composeSubst         :: TypeSubst -> TypeSubst -> TypeSubst
composeSubst s1 s2   = M.map (apply s1) s2 `M.union` s1
\end{code}

\subsection{Types Class}

From MG:
$$
\begin{array}{lll}
\lefteqn{\textbf{class}~Types~a~\textbf{where}}
\\ \quad ftv & :: & a \fun Set~String
\\ \quad apply & :: & Subst \fun a \fun a
\end{array}
$$

We use the MG \h{Types} class as is:
\begin{code}
class Types a where
    ftv    ::  a -> Set TypeVariable
    apply  ::  TypeSubst -> a -> a
\end{code}

We have instances for types, lists of types, and type-schemes:
\begin{code}
instance Types Type where
    ftv ArbType          =  S.empty
    ftv (TypeVar n)      =  S.singleton n
    ftv (TypeCons i ts)  =  S.unions $ map ftv ts
    ftv (AlgType i fs)   =  error ("AlgType.ftv NYfI: "++show i)
    ftv (FunType t1 t2)  =  ftv t1 `S.union` ftv t2
    ftv (GivenType _)    =  S.empty
    ftv BottomType       =  S.empty

    apply _ ArbType          =  ArbType
    apply s t@(TypeVar n)    =  case M.lookup n s of
                                  Nothing  ->  t
                                  Just t'  ->  t'
    apply s (TypeCons i ts)  =  TypeCons i $ map (apply s) ts
    apply s (AlgType i fs)   =  AlgType i $ map (algApply s) fs
      where algApply s (j,ts)  =  (j,map (apply s) ts)
    apply s (FunType t1 t2)  =  FunType (apply s t1) (apply s t2)
    apply _ t@(GivenType _)  =  t
    apply _ BottomType       =  BottomType

instance Types TypeScheme where
    ftv (Scheme vars t)      =  ftv t `S.difference` S.fromList vars

    apply s (Scheme vars t)  =  Scheme vars (apply (foldr M.delete s vars) t)

instance Types a => Types [a] where
    apply s  =  map (apply s)
    ftv      =  foldr (S.union . ftv)  S.empty 
\end{code}

\subsection{Type Environments}

A type environment is a mapping from a term variable to a type scheme.
For us variables are complicated, 
so we need to be careful about what we choose to be a ``variable''
for type-checking.
For instance, we expect $x$, $x'$ and $x_1$ to have the same type,
but we don't expect $x$ and $\lst x$ to have the same type.
In fact, the notion of a type for $\lst x$ isn't particularly useful.
At best, it would resolve into a product type once it was bound in a match to something concrete.
While a static variable $x$ is different from a dynamic $x$,
it is not helpful to have static variables that use the same identifiers
as dynamic ones.
In conclusion, we will also just associate types with variable identifiers.
\begin{code}
type TermVariable = Identifier
type Env = Map TermVariable TypeScheme
newtype TypeEnv = TypeEnv Env

instance Types TypeEnv where
    ftv (TypeEnv env)      =  ftv (M.elems env)
    apply s (TypeEnv env)  =  TypeEnv (M.map (apply s) env)
\end{code}

Removing an term variable from an environment:
\begin{code}
remove :: TypeEnv -> TermVariable -> TypeEnv
remove (TypeEnv env) var  =  TypeEnv (M.delete var env)

removeMany :: TypeEnv -> [TermVariable] -> TypeEnv
removeMany tenv [] = tenv
removeMany tenv (tv:tvs) = removeMany (remove tenv tv) tvs
\end{code}

\newpage
The function \h{generalize}, given an environment and type,
generates a type-scheme that pulls out type variables free in the type
that are not free in the environment:
\begin{code}
generalize        ::  TypeEnv -> Type -> TypeScheme
generalize env t  =   Scheme vars t
  where vars = S.toList (ftv t `S.difference` ftv env)
\end{code}

\subsection{Fresh Typenames}

We generate fresh names of the form prefix-number,
for a generally fixed prefix, and with an ascending numeric postfix.

\begin{code}
type FreshInts = [Int] -- should be an infinite strictly ascending list
newTypeVariable :: FreshInts -> Char -> (FreshInts,Type)
newTypeVariable (fi:fis) prefix = (fis,TypeVar $ jId (prefix : show fi))
\end{code}
We will choose to use `$\sim$` as the fixed prefix,
and expect all type-variables in theories
to start with a lowercase letter, 
so that generated names always precede those in the theories.
This is to support the need for equivalence classes of type-variables,
with canonical representatives, discussed below.
\begin{code}
newTyVar :: FreshInts -> (FreshInts,Type)
newTyVar fis = newTypeVariable fis genTypeRoot
genTypeRoot = '~' -- higher than A-Z,a-z
isGenTypeVar :: TypeVariable -> Bool
isGenTypeVar (Identifier (c:_) _)  =  c == genTypeRoot
isGenTypeVar _                        =  False
\end{code}


Replaces all bound type variables in a type
scheme with fresh type variables:
\begin{code}
instantiate :: FreshInts -> TypeScheme -> (FreshInts,Type)
instantiate fis (Scheme vars t) 
  = (fis',apply s t)
  where
    (fis',vnvs) = mapNTV fis [] vars
    mapNTV fis vnvs [] = (fis,vnvs)
    mapNTV fis vnvs (v:vars)
      = let (fis',nv) = newTyVar fis  
        in mapNTV fis' ((v,nv):vnvs) vars
    s = M.fromList vnvs                                 
\end{code}

\newpage
\section{Unification}

We use \h{MonadFail} here to handle errors, as per the rest of \reasonEq.

\subsection{Building Type-substitutions}

The ``occurs-check'' occurs whenever we create a identifier-type binding:
\begin{code}
varBind :: MonadFail mf => TypeVariable -> Type -> mf TypeSubst
varBind u t  
  | t == TypeVar u      =  return nullSubst
  | u `S.member` ftv t  =  fail 
                             ("occurs check fails: " 
                               ++ show u ++ " vs. " ++ show t)
  | otherwise           =  return $ M.singleton u t
\end{code}

\subsection{Most-general Unification}

\begin{code}
mgu :: MonadFail mf => FreshInts -> Type -> Type -> mf (FreshInts,TypeSubst)
mgu fis ArbType ArbType = return (fis,M.empty)
mgu fis (TypeVar u) t          =  do ts <- varBind u t ; return (fis,ts)
mgu fis t (TypeVar u)          =  do ts <- varBind u t ; return (fis,ts)
mgu fis tc1@(TypeCons _ _) tc2@(TypeCons _ _)
  | tc1 == tc2                 =  return (fis,M.empty)
mgu fis ta1@(AlgType _ _) ta2@(AlgType _ _)
  | ta1 == ta2                 =  return (fis,M.empty)
mgu fis (FunType l r) (FunType l' r')  
  =  do  (fis1,s1) <- mgu fis l l'
         (fis2,s2) <- mgu fis1 (apply s1 r) (apply s1 r')
         return ( fis2, s2 `composeSubst` s1 )
mgu fis (GivenType gt1) (GivenType gt2)
  | gt1==gt2                   =  return (fis,nullSubst)
mgu fis t1 t2                  =  fail ("mgu types don't unify:\n  t1 is "
                                        ++show t1
                                        ++"\n  t2 is "++show t2)
\end{code}

\newpage
\section{Type Inference}

\subsection{Type Inferencer}

This is the main entry point:
\begin{code}
typeInference :: MonadFail mf 
              => [VarTable] 
              -> Term 
              -> mf (Type,Term,TypeSubst)
typeInference vts trm
  = do  let (fis,env) = foldl (addVarType vts)  
                              ([1..],M.empty) 
                              (getTypedVars trm)
        -- ! fis is infinite !
        (_,(sub, typ)) <- inferTypes fis (TypeEnv env) trm
        let typ' = apply sub typ
        return (typ',settype typ' trm,sub)

getTypedVars :: Term -> [(Type,Variable)]
getTypedVars = mapsnd theStdVar . filter isStdTypedVar . S.toList . getTypedIds

isStdTypedVar :: (a, GenVar) -> Bool
isStdTypedVar (_,StdVar _)  =  True
isStdTypedVar _             =  False
\end{code}

Here we add types into the type environment, 
generating fresh type-variables when needed.
\begin{code}
addVarType :: [VarTable] 
           -> (FreshInts,Env) -> (Type,Variable)  -> (FreshInts,Env)
addVarType vts (fis,env) (typ@(GivenType _),v@(Vbl n _ _))
  = (fis, M.insert n (Scheme [] typ) env)
addVarType vts (fis,env) (_,v@(Vbl n _ _))
  = case lookupVarTables vts v of
      KnownTerm trm ->  foldl (addVarType vts) (fis,env) (getTypedVars trm)           
      KnownVar typ _ -> (fis, M.insert n (Scheme [] typ) env)
      -- we ignore DefaultType here - it is checked after type-inferencing
      -- generic or unknown
      _ -> let (fis',tv) = newTyVar fis 
           in (fis',M.insert n (Scheme [] tv) env)
\end{code}


\subsection{Infer Types}

We use some special names to identify lambdas and explicit application operators
\begin{code}
lambda = jId "lambda"
app = jId "@"
\end{code}

\TLEGEND 

\begin{code}
inferTypes :: MonadFail mf
           => FreshInts -> TypeEnv -> Term 
           -> mf (FreshInts,(TypeSubst, Type))
\end{code}

\subsubsection{Values}

From MG:

\includegraphics[scale=0.5]{doc/images/TI-ELit}

$\ITLIT$
\begin{code}
inferTypes fis _ (Val _ l) = return (fis,(nullSubst,valueType l))
\end{code}

\subsubsection{Variables}

From MG:

\includegraphics[scale=0.5]{doc/images/TI-EVar}

$$\ITVAR$$
\begin{code}
inferTypes fis (TypeEnv env) (Var _ (Vbl n _ _)) 
  = case M.lookup n env of
      Nothing     ->  fail $ "unbound variable: " ++ show n
      Just sigma  ->  do let (fis',t) = instantiate fis sigma
                         return (fis,(nullSubst, t))
\end{code}

\subsubsection{Typed Variables}

The term $\tt \tau v$ is an assertion that $v$ has type $\tau$,
and so it is itself of type $\Bool$.
However we need to record this in the type system.

$$\ITTVAR$$

\begin{code}
inferTypes fis (TypeEnv env) (VTyp t (Vbl n _ _)) 
  = do  let (fis1,tv) = newTyVar fis 
        (fis2,s) <- mgu fis1 tv t
        return (fis2,(s,t))
\end{code}


\newpage
\subsubsection{Function Application}

From MG:

\includegraphics[scale=0.5]{doc/images/TI-EApp}

$\IAPP$

\begin{code}
inferTypes fis env (Cons _ True f [e1,e2])
  | f == app 
  = do  let (fis1,tv) = newTyVar fis 
        (fis2,(s1, t1)) <- inferTypes fis1 env e1
        (fis3,(s2, t2)) <- inferTypes fis2 (apply s1 env) e2
        (fis4,s3) <- mgu fis3 (apply s2 t1) (FunType t2 tv)
        return (fis4,(s3 `composeSubst` s2 `composeSubst` s1, apply s3 tv))
\end{code}

\subsubsection{Curried Application}

$\ICURRY$

$\IDATA$
\begin{code}
inferTypes fis env econs@(Cons _ _ _ _)
  = inferTypes fis env $ consToApp econs
\end{code}

\newpage
\subsubsection{Variable Binding Constructs}

Both quantifier bindings ($\forall x \bullet p$)
and function abstractions ($\lambda x \bullet e$)
are handled in almost exact same way as far as type inference is concerned.
The difference is that the type of the quantifier is that of its body,
while the type of the abstraction is a higher-order function 
from the types of the binders to the type of the body.

We start with variable-list abstraction, 
which includes the classic typed lambda-calculus case.

From MG:

\includegraphics[scale=0.5]{doc/images/TI-EAbs}

$$\ITLAM$$

\begin{code}
inferTypes fis env (Lam typ lmbd vl e) = lamIT fis env e vl
  where
    lamIT fis env e [] = inferTypes fis env e
    lamIT fis env e (LstVar _:vl) = lamIT fis env e vl
    lamIT fis env e (StdVar v@(Vbl n _ _):vl) = do
      let (fis1,tv) = newTyVar fis
      let TypeEnv env' = remove env n
      let env'' = TypeEnv (env' `M.union` M.singleton n (Scheme [] tv))
      (fis2,(s1,t1)) <- lamIT fis1 env'' e vl
      return (fis2,(s1,FunType (apply s1 tv) t1))
\end{code} 

We then look at variable-set abstraction, 
which corresponds to the standard logic quantifiers.

$$\IQUANT$$

$$\IQUANTS$$

\begin{code}
inferTypes fis env (Bnd typ quant vs e)
  = do  let ids = getStdIds $ S.toList vs
        let (fis1,vl1,env1) = abstractBindingVars fis env ids
        (fis2,(s1, t1)) <- inferTypes fis1 env1 e
        return (fis2,(s1,t1))
\end{code}


\newpage
\subsubsection{Substitution}

From MG:

\includegraphics[scale=0.5]{doc/images/TI-ELet}

$$\ILET$$

We note that a let-expression $\LET x=e_1 \IN e_2$
is basically a single substitution $e_2[e_1/x]$.

$$\ISUBSTONE$$

\textbf{Note: }
in general (where no $x_i$ is same as $x_j$ for $i\neq j$):
$$
((e_0[e_1/x_1])[e_1/x_2])\dots)[e_n/x_n]
  \neq
  e_0[e_1,\dots,e_n/x_1,\dots,x_n]
$$
This means the multiple substitution case needs to be explicitly implemented,
with the simple form being just the case where $n=1$.

\TLEGEND 

Generalising to multiple substitution:

$$\ISUBST$$

\begin{code}
inferTypes fis env (Sub _ e2 (Substn ves lvlvs))
  = do  (fis1,sts) <- inferManyTypes fis env es 
        let TypeEnv env' = removeMany env xs 
        let tschemes = map (applyAndGen env) sts  
        let (tsubs,typs) = unzip sts 
        let vss = zip xs tschemes
        let env'' = TypeEnv $ envInsertMany vss env'  
        let s1 = foldl composeSubst M.empty tsubs
        (fis2,(s2, t2)) <- inferTypes fis1 (apply s1 env'') e2
        return (fis2,(s2 `composeSubst` s1, t2))
  where
    (vs,es) = unzip $ S.toList ves
    xs = map varId vs
    e1 = head es
    x = varId $ head vs
\end{code}

\subsubsection{Unimplemented}

In all other cases (if any) we simply return an empty type-substitution
--and the arbitrary type:
and the terms current type:
\begin{code}
--inferTypes fis env t = return (fis,(M.empty,ArbType))
inferTypes fis env t = return (fis,(M.empty,termtype t))
\end{code}

\newpage
\subsubsection{Support}

Type-inference for a list of terms.
We cannot just use map, because we need to thread the fresh integers,
and accumulate a substitution.
\begin{code}
inferManyTypes :: MonadFail mf
               => FreshInts -> TypeEnv -> [Term]
               -> mf (FreshInts,[(TypeSubst, Type)])
inferManyTypes fis env [] = return (fis,[])
inferManyTypes fis0 env (trm:trms) = do
  (fis1,st1) <- inferTypes fis0 env trm
  (fis2,sts2) <- inferManyTypes fis1 env trms
  return (fis2,st1:sts2)
\end{code}

Apply and Generalise:
\begin{code}
applyAndGen :: TypeEnv -> (TypeSubst,Type) -> TypeScheme
applyAndGen env (s,t) = generalize (apply s env) t
\end{code}

Insert Environment entries:
\begin{code}
envInsertMany :: [(TermVariable,TypeScheme)] -> Env -> Env
envInsertMany [] env = env
envInsertMany ((tv,ts):vss) env = envInsertMany vss (M.insert tv ts env)
\end{code}

Extracting standard variable identifiers from a general variable list:
\begin{code}
getStdIds :: VarList -> [Identifier]
getStdIds = fst . idsOf
\end{code}

We convert a quantifier with multiple abstraction variables
into a recursive nesting of lambdas with a single abstraction variable.
\begin{code}
abstractBindingVars  :: FreshInts -> TypeEnv -> [Identifier] 
                  -> (FreshInts,[Type],TypeEnv)
abstractBindingVars fis env []  =  (fis,[],env)
abstractBindingVars fis env (n:ns)
  =  let (fis1,tv,env1) = abstractBindingVar fis env n
         (fis2,tvs,env2) = abstractBindingVars fis1 env1 ns
     in  (fis2,tv:tvs,env2) 

abstractBindingVar :: FreshInts -> TypeEnv -> Identifier 
                  -> (FreshInts,Type,TypeEnv)
abstractBindingVar fis env n
  = let (fis1,tv) = newTyVar fis 
        TypeEnv env' = remove env n
        env'' = TypeEnv (env' `M.union` (M.singleton n (Scheme [] tv)))
    in (fis1,tv,env'')
\end{code}

We convert a cons $(f~e_1~e_2~\dots~e_n)$
into nested applications $(@~(\dots(@~(@~f~ e_1)~e_2)\dots)~e_n)$.
\begin{code}
consToApp :: Term -> Term
consToApp (Cons _ _ f es)
  = foldl mkApply (fromJust $ eVar ArbType (StaticVar f)) es
consToApp cons = cons

mkApply :: Term -> Term -> Term
mkApply f e = (Cons arbpred True app [f,e])
\end{code}

\newpage
\section{Type-Variable Equivalence}



Unification is used for type inference and results in a type-substitution that
maps type variables to types.
Of particular interest are mappings from type-variables
to types that are just a single type-variable,
as these effectively define the two variables as equivalent.
We want to make that equivalence relation manifest.

\subsection{Motivating Example}

Consider the following type-substitution:
\begin{eqnarray*}
   \sim_1 &\mapsto& \sim_3^*
\\ \sim_2 &\mapsto& \sim_3
\\ \sim_4 &\mapsto& \sim_3^*
\\ \sim_5 &\mapsto& (\sim_3^* \fun \sim_3^*)
\\ t   &\mapsto& \sim_3
\end{eqnarray*}
Here, $t$ was used in the type-signature for \h{hd} in the \h{Lists} theory,
while $\sim_1,\dots,\sim_5$ were generated by \h{addVarType}.
The issue is that inferred type for the candidate uses $\sim_3$  
which then doesn't match the use of $t$ in the pattern.
However, $t$ and $\sim_3$ (and $\sim_2$) are basically the same.

We can convert all type-variable bindings of the form $s \mapsto t$
into a equivalence $s \cong t$, which results in the following:
\begin{eqnarray*}
   \sim_1 &\mapsto& \sim_3^*
\\ \sim_2 & \cong & \sim_3
\\ \sim_4 &\mapsto& \sim_3^*
\\ \sim_5 &\mapsto& (\sim_3^* \fun \sim_3^*)
\\ t   & \cong & \sim_3
\end{eqnarray*}
We immediately get the following equivalence classes:
$
  \setof{\sim_1}, \setof{t,\sim_2,\sim_3}, \setof{\sim_4}, \setof{\sim_5}
$.
What we now do is start with non-generated type-variables
 (here just $t$) and substitute,
in this case mapping $\sim_2$ and $\sim_3$ to $t$.
\begin{eqnarray*}
   \sim_1 &\mapsto& t^*
\\ \sim_2 &\mapsto & t
\\ \sim_4 &\mapsto& t^*
\\ \sim_5 &\mapsto& (t^* \fun t^*)
\\ \sim_3 &\mapsto& t
\end{eqnarray*}
Example coded up:
\begin{code}
hdConsTl = M.fromList 
    [ (_1, TypeCons star [TypeVar _3]) 
    , (_2, TypeVar _3)
    , (_4, TypeCons star [TypeVar _3])
    , (_5, FunType (TypeCons star [TypeVar _3]) (TypeCons star [TypeVar _3]))
    , ( t, TypeVar _3)]
  where mktyvar n = jId (genTypeRoot : show n)
        [_1,_2,_3,_4,_5] = map mktyvar  [1..5]
        star = jId "*"
        t = jId "t"
\end{code}


\subsection{Implementation}

We represent 
$
\setof{i_{11},\dots,i_{1N_1}},
\dots,
\setof{i_{k1},\dots,i_{kN_k}}
\dots,
\setof{i_{N1},\dots,i_{NN_N}}
$
by sorted nested lists, to begin with.
In reality we may want to also have a map from type-variables to their canonical form.
\begin{code}
type TypeVarMap = Map TypeVariable Type
type CanonicalMap = Map TypeVariable TypeVariable
-- typeVarEquivalence :: TypeSubst -> ([([TypeVariable],Type)],CanonicalMap)
typeVarEquivalence :: TypeSubst -> Map TypeVariable Type
typeVarEquivalence tsubst = M.fromList $ tVE $ M.toList tsubst

tVE :: [(TypeVariable,Type)] -> [(TypeVariable,Type)]
-- non generated typevars occur first
tVE [] =  []
tVE tvtyps@((ti,TypeVar tv):tvtyps')
  | isGenTypeVar ti = tvtyps -- all non-generated type-vars have been processed
  | otherwise = (tv,TypeVar ti) : ( tVE $ map (tvReplace tv ti) tvtyps' )
-- skip non-typevar types
tVE (tvtyp:tvtyps) = tvtyp : tVE tvtyps

tvReplace :: TypeVariable -> TypeVariable 
          -> (TypeVariable,Type) -> (TypeVariable,Type)
tvReplace tv ti ( tv' , TypeVar tv'' )
  | tv == tv''  =  (tv',TypeVar ti)
tvReplace tv ti ( tv' , TypeCons i ts )
               =  (tv',TypeCons i $ map (tvReplace' tv ti) ts)
tvReplace tv ti ( tv' , FunType td tr )
               =  (tv',FunType (tvReplace' tv ti td) (tvReplace' tv ti tr))
tvReplace _ _ tvt = tvt

tvReplace' :: TypeVariable -> TypeVariable -> Type -> Type
tvReplace' tv ti typ = snd (tvReplace tv ti (ti,typ))
\end{code}



We switch to having ordered lists of equivalent type-variables
\begin{eqnarray*}
   \seqof{\sim_1} &\mapsto& \sim_3^*
\\ \seqof{\sim_2} &\mapsto& \sim_3
\\ \seqof{\sim_4} &\mapsto& \sim_3^*
\\ \seqof{\sim_5} &\mapsto& (\sim_3^* \fun \sim_3^*)
\\ \seqof{t}   &\mapsto& \sim_3
\end{eqnarray*}
\begin{code}
mkEqvTypePair :: (TypeVariable,Type) -> ([TypeVariable],Type)
mkEqvTypePair (tv,typ@(TypeVar tv')) = ([tv,tv'],typ)
mkEqvTypePair (tv,typ) = ([tv],typ)
\end{code}

We then group type-variable lists by their associated type
\begin{eqnarray*}
   \seqof{\sim_1,\sim_4} &\mapsto& \sim_3^*
\\ \seqof{\sim_2,\sim_3,t} &\mapsto& \sim_3
\\ \seqof{\sim_5} &\mapsto& (\sim_3^* \fun \sim_3^*)
\end{eqnarray*}
\begin{code}
groupByType :: [([TypeVariable],Type)] -> [([TypeVariable],Type)]
groupByType [] = []
groupByType ((tvs,typ):tvstyps) 
  = grpByType tvs typ $ groupByType tvstyps

grpByType tvs typ [] = [(tvs,typ)]
grpByType tvs typ (tvstyp@(tvs',typ'):tvstyps)
  | typ == typ'  =  grpByType (tvs `mrg` tvs') typ tvstyps
  | otherwise    =  tvstyp : grpByType tvs typ tvstyps

xs `mrg` ys =  nub $ sort (xs++ys)
\end{code}

Finally, we replace all type-variables in the types 
by their corresponding canonical type-variable:
\begin{eqnarray*}
   \seqof{\sim_1,\sim_4} &\mapsto& \sim_2^*
\\ \seqof{\sim_2,\sim_3,t} &\mapsto& \sim_2
\\ \seqof{\sim_5} &\mapsto& (\sim_2^* \fun \sim_2^*)
\end{eqnarray*}
We start by building the ``canonical map'' that maps a type-variable
to its canonical representation:
$$
\{
\sim_1 \mapsto \sim_1
,
\sim_2 \mapsto \sim_2
,
\sim_3 \mapsto \sim_2
,
\sim_4 \mapsto \sim_1
,
\sim_5 \mapsto \sim_5
,
t       \mapsto \sim_2
\}
$$
\begin{code}
mkCanonicalMap :: [([TypeVariable],Type)] -> CanonicalMap
mkCanonicalMap = M.unions . map mkCanonMap

mkCanonMap :: ([TypeVariable],Type) -> CanonicalMap
mkCanonMap ([],_) = M.empty
mkCanonMap (tvs@(tv:_),_) = M.fromList $ map (addrng tv) tvs

addrng x y = (y,x)
\end{code}
We then map the canonical map over every type present:
\begin{code}
mkCanonicalTypes :: CanonicalMap -> Type -> Type
mkCanonicalTypes canon (TypeVar i) 
  =  TypeVar $ applyMap canon i
mkCanonicalTypes canon (TypeCons i ts)
  =  TypeCons i $ map (mkCanonicalTypes canon) ts
mkCanonicalTypes canon (AlgType i fs)
  =  AlgType i $ map (mkCanonicalFields canon) fs
mkCanonicalTypes canon (FunType t1 t2)
  =  FunType (mkCanonicalTypes canon t1) (mkCanonicalTypes canon t2)
-- ArbType, GivenType, BottomType are unchanged
mkCanonicalTypes canon typ = typ

mkCanonicalFields canon (i,ts) = (i,map (mkCanonicalTypes canon) ts)

applyMap :: CanonicalMap -> TypeVariable -> TypeVariable
applyMap mapping x 
  = case M.lookup x mapping of
      Nothing -> x
      Just y  -> y
\end{code}

Finally, building a type-variable binary relation from a canonical map:
\begin{code}
type TypCmp = Type -> Type -> Bool


canoniseTypes :: TypCmp -> CanonicalMap -> TypCmp
canoniseTypes typcmp canon t1 t2
  = mkCanonicalTypes canon t1 `typcmp` mkCanonicalTypes canon t2
\end{code}





