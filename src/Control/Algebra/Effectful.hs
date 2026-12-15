{-# LANGUAGE UndecidableInstances #-}

-- | 2-morphisms (transformations) and Effectful Algebras (Chapter 6.3 of
-- arXiv:2504.10314, Definitions 6.1–6.3 & Proposition 6.2).
--
-- An algebra for an effectful multicategory @C@ in a target effectful
-- multicategory @D@ is a morphism @F : C -> D@ mapping source sorts via
-- defunctionalized type family 'Apply'; a morphism of algebras is a 2-morphism
-- @eta : F => G@ indexed by a sort witness @s a@, with /pure/ unary components
-- @eta_A in D(F A; G A)_0@ satisfying the naturality square (Definition 6.1).
module Control.Algebra.Effectful
  ( -- * Defunctionalized object mappings for non-identity algebras
    Apply
  , MapCtx
  , IdTag
    -- * Morphisms of effectful multicategories (Algebras)
  , EffectfulMorphism (..)
    -- * 2-morphisms / Algebra homomorphisms (Definition 6.1 & Proposition 6.2)
  , Transformation (..)
  , idTrans
  , compTrans
    -- * Concrete Algebra Example: Counter / Logger Theory
  , CounterAlgebra (..)
  , statefulCounterAlgebra
  , traceCounterAlgebra
  , exceptCounterAlgebra
  ) where

import Control.Category.Multicategory
import Control.Category.Premulticategory
import Data.HList.Context
import Data.Kind (Type)

-- | Defunctionalized object-level mapping @F(a)@ for multicategory morphisms.
type family Apply (f :: Type) (a :: j) :: k

-- | Lift an object-level mapping @f@ across a context @[A1, ..., An]@.
type family MapCtx (f :: Type) (xs :: [j]) :: [k] where
  MapCtx _ '[] = '[]
  MapCtx f (x ': xs) = Apply f x ': MapCtx f xs

-- | Tag for the identity object mapping @Apply IdTag a = a@.
data IdTag
type instance Apply IdTag a = a

-- | A morphism @(f0, f1) : (C0, C1) -> (D0, D1)@ of effectful / duoidally
-- enriched multicategories with object map @f@ (Definition 4.5 & Lemma 6.8).
data EffectfulMorphism f (c0 :: [j] -> j -> Type) (c1 :: [j] -> j -> Type) d0 d1 = EffectfulMorphism
  { mapPure :: forall xs b. c0 xs b -> d0 (MapCtx f xs) (Apply f b)
  , mapEff :: forall xs b. c1 xs b -> d1 (MapCtx f xs) (Apply f b)
  }

-- | A 2-morphism (transformation) @eta : f => g@ between two algebras
-- @f, g : C -> D@ over source sorts witnessed by @s :: j -> Type@ (Definition 6.1).
--
-- Indexing by @s a@ both preserves the source/target algebra tags @f, g@ in
-- the type system and avoids the parametricity collapse of unconstrained
-- @forall a. d0 '[a] a@, allowing genuine non-trivial homomorphisms (e.g.
-- @length :: [()] -> Int@ between list-carrier and integer-carrier algebras).
newtype Transformation (s :: j -> Type) d0 (f :: Type) (g :: Type) = Transformation
  { component :: forall (a :: j). s a -> d0 '[Apply f a] (Apply g a)
  }

-- | Identity 2-morphism @id_f : f => f@ (Proposition 6.2).
idTrans :: Multicategory d0 => Transformation s d0 f f
idTrans = Transformation (const mcId)

-- | Vertical composition @eps * eta : f => h@ of 2-morphisms (Proposition 6.2).
compTrans
  :: Multicategory d0
  => Transformation s d0 g h
  -> Transformation s d0 f g
  -> Transformation s d0 f h
compTrans (Transformation eps) (Transformation eta) =
  Transformation $ \sa ->
    mcComp (eps sa) (APCons (SCons SNil) (eta sa) APNil)

-- | A concrete multi-ary effectful theory: an integer register with a pure
-- addition operation and an effectful @tick@ (mutate/log/guard) operation.
--
-- Interpreting this theory into different target effectful multicategories
-- ('StatefulFn', 'TraceFn', 'ExceptFn') realizes Definition 6.3.
data CounterAlgebra c0 c1 = CounterAlgebra
  { algAdd :: c0 '[Int, Int] Int
  , algTick :: c1 '[Int] Int
  }

-- | Stateful realization in @C_Int@ (Example 4.7): @tick(x)@ adds @x@ to the
-- mutable state and returns the updated state.
statefulCounterAlgebra :: CounterAlgebra PureFn (StatefulFn Int)
statefulCounterAlgebra =
  CounterAlgebra
    { algAdd = pureBinary (+)
    , algTick = statefulUnary (\x s -> let s' = s + x in (s', s'))
    }

-- | Trace realization in @TraceFn [String]@: @tick(x)@ logs the argument and
-- passes it through, making left-to-right vs right-to-left order observable.
traceCounterAlgebra :: CounterAlgebra PureFn (TraceFn [String])
traceCounterAlgebra =
  CounterAlgebra
    { algAdd = pureBinary (+)
    , algTick = traceUnary (\x -> (x, ["tick:" <> show x]))
    }

-- | Exceptional realization in @ExceptFn String@: @tick(x)@ fails on negative
-- inputs, making short-circuit order observable when two inputs fail.
exceptCounterAlgebra :: CounterAlgebra PureFn (ExceptFn String)
exceptCounterAlgebra =
  CounterAlgebra
    { algAdd = pureBinary (+)
    , algTick = exceptUnary (\x -> if x < 0 then Left ("neg:" <> show x) else Right x)
    }
