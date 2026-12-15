-- | Free effectful multicategory over an arbitrary two-sorted signature
-- @(pureSig, effSig)@ (Chapters 3–4 of arXiv:2504.10314).
--
-- Given a signature of pure operations @pureSig xs b@ and effectful operations
-- @effSig xs b@, 'FreePure' and 'FreeEff' form the free 'EffectfulMulticategory'
-- whose universal property is given by 'foldFreePure' and 'foldFreeEff':
-- supplying interpretations of the generators uniquely determines an effectful
-- algebra into /any/ target 'EffectfulMulticategory'.
module Control.Category.Effectful.Free
  ( FreePure (..)
  , FreeEff (..)
  , foldFreePure
  , foldFreeEff
  ) where

import Control.Category.Duoidal.Context
import Control.Category.Effectful
import Control.Category.Multicategory
import Control.Category.Premulticategory
import Data.Kind (Type)

-- | Free pure multicategory over a signature @pureSig@.
data FreePure (pureSig :: [Type] -> Type -> Type) (xs :: [Type]) (b :: Type) where
  FPId :: FreePure pureSig '[a] a
  FPOp :: pureSig xs b -> FreePure pureSig xs b
  FPComp
    :: FreePure pureSig (Targets ps) b
    -> AllPure (FreePure pureSig) ps
    -> FreePure pureSig (FlatInputs ps) b

instance Multicategory (FreePure pureSig) where
  mcId = FPId
  mcComp = FPComp

-- | Free effectful premulticategory over @(pureSig, effSig)@.
--
-- Every 'FreePure' term embeds via 'FEVal' (@J@), while 'FESubst' sequences
-- effectful computations explicitly at a typed slot.
data FreeEff
  (pureSig :: [Type] -> Type -> Type)
  (effSig :: [Type] -> Type -> Type)
  (xs :: [Type])
  (b :: Type)
  where
  FEVal :: FreePure pureSig xs b -> FreeEff pureSig effSig xs b
  FEOp :: effSig xs b -> FreeEff pureSig effSig xs b
  FESubst
    :: SList pre
    -> SList delta
    -> SList post
    -> FreeEff pureSig effSig (pre ++ (a ': post)) b
    -> FreeEff pureSig effSig delta a
    -> FreeEff pureSig effSig (pre ++ (delta ++ post)) b

instance Premulticategory (FreeEff pureSig effSig) where
  pmId = FEVal FPId
  pmSubst = FESubst

instance EffectfulMulticategory (FreePure pureSig) (FreeEff pureSig effSig) where
  embedPure = FEVal

-- | Universal property (pure part): interpret a 'FreePure' term into any
-- 'Multicategory' @c0@.
foldFreePure
  :: Multicategory c0
  => (forall xs b. pureSig xs b -> c0 xs b)
  -> FreePure pureSig ys r
  -> c0 ys r
foldFreePure _ FPId = mcId
foldFreePure interpP (FPOp op) = interpP op
foldFreePure interpP (FPComp f args) =
  mcComp (foldFreePure interpP f) (mapAllPure (foldFreePure interpP) args)
  where
    mapAllPure
      :: (forall d a. FreePure pureSig d a -> c0 d a)
      -> AllPure (FreePure pureSig) ps
      -> AllPure c0 ps
    mapAllPure _ APNil = APNil
    mapAllPure g (APCons sd u rest) = APCons sd (g u) (mapAllPure g rest)

-- | Universal property (effectful part): interpret a 'FreeEff' term into any
-- 'EffectfulMulticategory' @(c0, c1)@ given interpretations of the pure and
-- effectful generators.
foldFreeEff
  :: EffectfulMulticategory c0 c1
  => (forall xs b. pureSig xs b -> c0 xs b)
  -> (forall xs b. effSig xs b -> c1 xs b)
  -> FreeEff pureSig effSig ys r
  -> c1 ys r
foldFreeEff interpP _ (FEVal v) = embedPure (foldFreePure interpP v)
foldFreeEff _ interpE (FEOp op) = interpE op
foldFreeEff interpP interpE (FESubst sPre sDelta sPost t u) =
  pmSubst sPre sDelta sPost (foldFreeEff interpP interpE t) (foldFreeEff interpP interpE u)
