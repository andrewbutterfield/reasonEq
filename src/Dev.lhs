\section{Development Stuff}
\begin{verbatim}
Copyright  Andrew Butterfield (c) 2017--18

LICENSE: BSD3, see file LICENSE at reasonEq root
\end{verbatim}
\begin{code}
module Dev
( devInitState
, devBIRemind
, devListAllBuiltins
, devInstallBuiltin
, devResetBuiltin
, devUpdateBuiltin
, typeATheory
)
where

import qualified Data.Map as M
import Data.Maybe
import Data.List
import Control.Monad

import YesBut
import Utilities
import LexBase
import Variables
import AST
import VarData
import SideCond
import Assertions
import Theories
import ProofSettings
import MatchContext
import LiveProofs
import REqState
import StdSignature
import Equivalence
import Negation
import Disjunction
import Conjunction
import AndOrInvert
import Implication
import ForAll
import Exists
import Closure
import LTL
import Equality
import Arithmetic
import Sets
import Lists
import UTP.Base
import UTP.While.Common
import UTP.While.Design
import UTP.Designs
import UTP.UTCP
import Proto

import Debugger
\end{code}


\subsection{Introduction}

This module provides behaviours that are only enabled if the prover 
is started in ``development mode''.
The precise behaviour of enabling development mode may change over time.

\subsection{Development State}

\subsubsection{Directory}

We assume the the development project directory is defined as an immediate
subdirectory called \texttt{devproj}
of the current directory from which the program was launched.

\begin{code}
devProjectDir = "devproj"
\end{code}

\newpage
\subsubsection{Initial State}

We present the initial state in development mode,
which currently initialises state as having
the standard logic signature defined,
and all builtin theories installed.
\begin{code}
devInitState
 = REqState { inDevMode = True
            , projectDir = devProjectDir
            , modified = False
            , prfSettings = initProofSettings
            , theories = devTheories
            , currTheory = equivName
            , liveProofs = M.empty }

devTheories = foldl forceAddTheory noTheories $ devKnownBuiltins
forceAddTheory ths th 
  = case addTheory th ths of
      Yes ths' -> ths'
      But msgs -> error $ unlines' (thName th : msgs)

devKnownBuiltins  = [ equivTheory
                    , notTheory
                    , disjTheory
                    , conjTheory
                    , aoiTheory
                    , implTheory
                    , equalityTheory
                    , forallTheory
                    , existsTheory
                    , closureTheory
                    , ltlTheory
                    , arithmeticTheory
                    , setTheory
                    , listTheory
                    , utpBase_Theory
                    , utpWC_Theory
                    , designTheory
                    , utpWD_Theory
                    , utcpTheory
                    , protoTheory
                    ]

\end{code}

\newpage
\subsection{Development Features}


\subsubsection{Listing Builtin Theories}

Listing builtin theories:
\begin{code}

biLkp :: String -> [Theory] -> Maybe Theory
biLkp _ []  = Nothing
biLkp nm (th:ths)
 | nm == thName th  =  Just th
 | otherwise        =  biLkp nm ths

devListAllBuiltins :: String
devListAllBuiltins
  = summarise $ map thName devKnownBuiltins
  where
       summarise = intercalate " ; "
    -- summarise = unlines'

devBIRemind :: String
devBIRemind
  = "Remember to update Dev.devKnownBuiltins with new builtins."
\end{code}

\subsubsection{Installing Builtin Theories}

\begin{code}
devInstallBuiltin :: REqState -> String -> IO (Maybe String,REqState)
devInstallBuiltin reqs thnm
  = case biLkp thnm devKnownBuiltins of
      Nothing
        -> return ( Just ("devInstallBuiltin: no builtin theory '"++thnm++"'")
                  , reqs)
      Just thry
        -> case addTheory thry $ theories reqs of
             But msgs -> return ( Just $ unlines' msgs,reqs )
             Yes thrys' -> return ( Nothing
                                  , changed reqs{ theories=thrys'
                                                , currTheory=thnm } )
\end{code}


\subsubsection{Resetting Existing Theory}

Only safe if the builtin version has the same dependency list
as the theory being replaced.
\begin{code}
devResetBuiltin :: REqState -> String -> IO (Maybe String,REqState)
devResetBuiltin reqs thnm
  = case biLkp thnm devKnownBuiltins of
     Nothing
      -> return ( Just ("devResetBuiltin: no builtin theory '"++thnm++"'")
                , reqs)
     Just thry0
      -> do let thrys  = theories reqs
            case replaceTheory thnm thry0 thrys of
              But msgs   ->  return ( Just $ unlines' msgs, reqs )
              Yes thrys' ->  return ( Nothing, changed reqs{theories=thrys'} )
\end{code}

\newpage

\subsubsection{Updating Existing Theory}

This is also only safe if the builtin version has the same dependency list
as the theory being replaced.
\begin{code}
devUpdateBuiltin :: REqState -> String -> Bool -> IO (Maybe String,REqState)
devUpdateBuiltin reqs thnm force
  = case biLkp thnm devKnownBuiltins of
     Nothing
      -> return ( Just ("devUpdateBuiltin: no builtin theory '"++thnm++"'")
                , reqs)
     Just thry0
      -> do let thrys  = theories reqs
            case updateTheory thnm thry0 force thrys of
              But msgs   ->  return ( Just $ unlines' msgs, reqs )
              Yes thrys' ->  return ( Nothing, changed reqs{theories=thrys'} )
\end{code}


\subsubsection{Typing A Theory}

Runs type-inference over all the assertions in a theory.
\begin{code}
typeATheory :: REqState -> [String] -> IO (String,REqState)
typeATheory reqs str = do
  putStrLn "Typing current theory...."
  currThry <- getCurrentTheory reqs
  let thNm = thName currThry
  let theDAG = theories reqs
  let deps = getTheoryDeps' thNm theDAG
  let typedThry = typeTheTheory thNm theDAG currThry
  putStrLn "...typing done!"
  showTheoryTypes typedThry
  if currThry == typedThry
  then return ("No change to types in theory "++thNm,reqs)
  else do putStrLn "Types changed !!!"
          -- showTheoryTypes typedThry
          let reqs' = theories__ (replaceTheory' typedThry) reqs
          return ("Types changed",reqs')
\end{code}

\begin{code}
showTheoryTypes thry = do
  putStrLn "=========\nLAW TYPES"
  sequence_ (map showLawTypes (laws thry))
  putStrLn "================\nCONJECTURE TYPES"
  sequence_ (map showConjTypes (conjs thry))

showConjTypes :: NmdAssertion -> IO ()
showConjTypes (nm,Assertion tm _) = do
  putStrLn ('\n':nm++" :")
  putStrLn $ shFocusType 4 tm


showLawTypes :: Law -> IO ()
showLawTypes (nmdassn,_) =  showConjTypes nmdassn
\end{code}