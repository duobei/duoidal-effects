-- | A small fine-grained Call-by-Value (CBV) EDSL modeled directly on the
-- two-judgement syntax of Section 4.2 of arXiv:2504.10314:
--
--   * Pure value judgements @Gamma |-v M : A@ ('ValTerm')
--   * Effectful computation judgements @Gamma |-c M : A@ ('CompTerm')
--
-- Every value embeds into a computation via 'Val' (@J@), and unary slot
-- substitution ('Let') forces explicit sequencing of effectful computations.
module Language.CBV.Effectful
  ( ValTerm (..)
  , CompTerm (..)
  , evalVal
  , evalComp
  ) where

import Control.Algebra.Effectful (CounterAlgebra (..))
import Control.Category.Effectful (EffectfulMulticategory (..))
import Control.Category.Multicategory (Multicategory (..))
import Control.Category.Premulticategory (Premulticategory (..))
import Data.HList.Context
import Data.Kind (Type)

-- | Pure value terms @Gamma |-v M : A@ interpreted in @C0@.
data ValTerm (xs :: [Type]) (b :: Type) where
  VVar :: ValTerm '[a] a
  VAdd :: ValTerm '[Int, Int] Int
  VComp :: ValTerm (Targets ps) b -> AllPure ValTerm ps -> ValTerm (FlatInputs ps) b

-- | Effectful computation terms @Gamma |-c M : A@ interpreted in @C1@.
data CompTerm (xs :: [Type]) (b :: Type) where
  -- | Inclusion @J : (Gamma |-v M : B) -> (Gamma |-c JM : B)@.
  CVal :: ValTerm xs b -> CompTerm xs b
  -- | Primitive effectful operation @tick : [Int] -> Int@.
  CTick :: CompTerm '[Int] Int
  -- | Explicit unary sequencing @t[Gamma, u, Gamma']@.
  CSubst
    :: SList pre
    -> SList delta
    -> SList post
    -> CompTerm (pre ++ (a ': post)) b
    -> CompTerm delta a
    -> CompTerm (pre ++ (delta ++ post)) b

-- | Interpret a pure 'ValTerm' into the pure part @c0@ of any 'CounterAlgebra'.
evalVal :: Multicategory c0 => CounterAlgebra c0 c1 -> ValTerm xs b -> c0 xs b
evalVal _ VVar = mcId
evalVal alg VAdd = algAdd alg
evalVal alg (VComp f args) = mcComp (evalVal alg f) (mapAllPure (evalVal alg) args)
  where
    mapAllPure
      :: (forall d a. ValTerm d a -> c0 d a)
      -> AllPure ValTerm ps
      -> AllPure c0 ps
    mapAllPure _ APNil = APNil
    mapAllPure g (APCons sd v rest) = APCons sd (g v) (mapAllPure g rest)

-- | Interpret an effectful 'CompTerm' into any 'EffectfulMulticategory' algebra.
evalComp
  :: EffectfulMulticategory c0 c1
  => CounterAlgebra c0 c1
  -> CompTerm xs b
  -> c1 xs b
evalComp alg (CVal v) = embedPure (evalVal alg v)
evalComp alg CTick = algTick alg
evalComp alg (CSubst sPre sDelta sPost t u) =
  pmSubst sPre sDelta sPost (evalComp alg t) (evalComp alg u)
