module Test.Duoidal.Equivalence (tests) where

import Control.Category.Duoidal.Arrow (ArrowObj (..), Funny1 (..))
import Control.Category.Duoidal.Context
import Control.Category.Effectful
import Control.Category.Enriched.Duoidal
import Control.Category.Multicategory
import Control.Category.Premulticategory
import Hedgehog
import Hedgehog.Gen qualified as Gen
import Hedgehog.Range qualified as Range
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Hedgehog (testProperty)

tests :: TestTree
tests =
  testGroup
    "Chapter 6.2: Duoidally Enriched Multicategories & Equivalence (Lemma 6.7)"
    [ testProperty "Lemma 6.7 (1a): embed(psub t u1 u2) == esub (embed t) [embed u1, u2]" prop_compCoherence1a
    , testProperty "Lemma 6.7 (1b): promoting slot 0 vs slot 1 of pure args agrees" prop_compCoherence1b
    , testProperty "Lemma 6.7 (n = 0): nullary esub with EffNil is identity" prop_esubNullary
    , testProperty "Bridge (Ch. 5 -> Ch. 6): esubBinaryFunny matches esub on both branches" prop_esubBinaryFunny
    , testProperty "Lemma 6.7 (2 & 3): left and right unitality of esub" prop_esubUnitality
    , testProperty "Lemma 6.7 (4b): single-effectful associativity of esub" prop_esubAssociativity
    , testProperty "Equivalence round-trip: substFromDuoidal == pmSubst (StatefulFn)" prop_roundTripStateful
    , testProperty "Equivalence round-trip: substFromDuoidal == pmSubst (TraceFn)" prop_roundTripTrace
    , testProperty "Equivalence round-trip: substFromDuoidal == pmSubst (ExceptFn)" prop_roundTripExcept
    ]

genSmall :: Gen Int
genSmall = Gen.int (Range.linear (-50) 50)

prop_compCoherence1a :: Property
prop_compCoherence1a = property $ do
  x <- forAll genSmall
  y <- forAll genSmall
  s0 <- forAll genSmall
  k1 <- forAll genSmall
  k2 <- forAll genSmall
  let t = pureBinary (\a b -> a * 2 + b)
      u1 = pureUnary (+ k1)
      u2 = pureUnary (* k2)
      s1 = SCons SNil
      pureArgs = APCons s1 u1 (APCons s1 u2 APNil)
      lhs :: StatefulFn Int '[Int, Int] Int
      lhs = embed homArrow (psub t pureArgs)
      rhs :: StatefulFn Int '[Int, Int] Int
      rhs = esub (embed homArrow t) (EffHere s1 (embed homArrow u1) (APCons s1 u2 APNil))
      inp = HCons x (HCons y HNil)
  runStatefulFn lhs inp s0 === runStatefulFn rhs inp s0

prop_compCoherence1b :: Property
prop_compCoherence1b = property $ do
  x <- forAll genSmall
  y <- forAll genSmall
  s0 <- forAll genSmall
  k1 <- forAll genSmall
  k2 <- forAll genSmall
  let t :: StatefulFn Int '[Int, Int] Int
      t = statefulBinary (\a b s -> (a + b + s, s * 2 + 1))
      u1 = pureUnary (+ k1)
      u2 = pureUnary (subtract k2)
      s1 = SCons SNil
      slot0 = esub t (EffHere s1 (embedPure u1) (APCons s1 u2 APNil))
      slot1 = esub t (EffThere s1 u1 (EffHere s1 (embedPure u2) APNil))
      inp = HCons x (HCons y HNil)
  runStatefulFn slot0 inp s0 === runStatefulFn slot1 inp s0

prop_esubNullary :: Property
prop_esubNullary = property $ do
  s0 <- forAll genSmall
  let c :: StatefulFn Int '[] Int
      c = StatefulFn $ \HNil s -> (s + 10, s + 1)
  runStatefulFn (esub c EffNil) HNil s0 === runStatefulFn c HNil s0

prop_esubBinaryFunny :: Property
prop_esubBinaryFunny = property $ do
  x <- forAll genSmall
  y <- forAll genSmall
  s0 <- forAll genSmall
  let t :: StatefulFn Int '[Int, Int] Int
      t = statefulBinary (\a b s -> (a * 2 + b + s, s + 1))
      p = pureUnary (+ 3)
      e = statefulUnary (\a s -> (a + s, s * 2))
      s1 = SCons SNil
      inp = HCons x (HCons y HNil)
      lhsL = esubBinaryFunny s1 s1 t (LeftPure p e)
      rhsL = esub t (EffThere s1 p (EffHere s1 e APNil))
      lhsR = esubBinaryFunny s1 s1 t (RightPure e p)
      rhsR = esub t (EffHere s1 e (APCons s1 p APNil))
  runStatefulFn lhsL inp s0 === runStatefulFn rhsL inp s0
  runStatefulFn lhsR inp s0 === runStatefulFn rhsR inp s0

prop_esubUnitality :: Property
prop_esubUnitality = property $ do
  x <- forAll genSmall
  y <- forAll genSmall
  s0 <- forAll genSmall
  let u :: StatefulFn Int '[Int] Int
      u = statefulUnary (\a s -> (a + s, s + 3))
      t :: StatefulFn Int '[Int, Int] Int
      t = statefulBinary (\a b s -> (a - b + s, s * 2))
      s1 = SCons SNil
      inp1 = HCons x HNil
      inp2 = HCons x (HCons y HNil)
  -- Left unitality: id[u] == u
  runStatefulFn (esub (embedPure dId) (EffHere s1 u APNil)) inp1 s0
    === runStatefulFn u inp1 s0
  -- Right unitality at slot 0 and slot 1
  runStatefulFn (esub t (EffHere s1 (embedPure dId) (APCons s1 dId APNil))) inp2 s0
    === runStatefulFn t inp2 s0
  runStatefulFn (esub t (EffThere s1 dId (EffHere s1 (embedPure dId) APNil))) inp2 s0
    === runStatefulFn t inp2 s0

prop_esubAssociativity :: Property
prop_esubAssociativity = property $ do
  x <- forAll genSmall
  y <- forAll genSmall
  z <- forAll genSmall
  s0 <- forAll genSmall
  let t :: StatefulFn Int '[Int, Int] Int
      t = statefulBinary (\a b s -> (a + b + s, s + 1))
      u1 :: PureFn '[Int] Int
      u1 = pureUnary (+ 5)
      u2 :: StatefulFn Int '[Int, Int] Int
      u2 = statefulBinary (\a b s -> (a * b + s, s + 2))
      v1 :: PureFn '[Int] Int
      v1 = pureUnary (* 2)
      v2 :: StatefulFn Int '[Int] Int
      v2 = statefulUnary (\a s -> (a - s, s * 3))
      v3 :: PureFn '[Int] Int
      v3 = pureUnary (+ 7)
      s1 = SCons SNil
      s2 = SCons s1
      -- LHS: t[u1(v1), u2[v2, v3]]
      u1v1 = psub u1 (APCons s1 v1 APNil)
      u2v2v3 = esub u2 (EffHere s1 v2 (APCons s1 v3 APNil))
      lhs = esub t (EffThere s1 u1v1 (EffHere s2 u2v2v3 APNil))
      -- RHS: (t[u1, u2])[v1, v2, v3]
      tu = esub t (EffThere s1 u1 (EffHere s2 u2 APNil))
      rhs = esub tu (EffThere s1 v1 (EffHere s1 v2 (APCons s1 v3 APNil)))
      inp3 = HCons x (HCons y (HCons z HNil))
  runStatefulFn lhs inp3 s0 === runStatefulFn rhs inp3 s0

prop_roundTripStateful :: Property
prop_roundTripStateful = property $ do
  x <- forAll genSmall
  y <- forAll genSmall
  s0 <- forAll genSmall
  let t :: StatefulFn Int '[Int, Int] Int
      t = statefulBinary (\a b s -> (a * 3 - b + s, s + 4))
      u :: StatefulFn Int '[Int] Int
      u = statefulUnary (\a s -> (a + s, s * 2 + 1))
      s1 = SCons SNil
      inp = HCons x (HCons y HNil)
  -- Slot 0 (pre = [], post = [Int])
  runStatefulFn (substFromDuoidal SNil s1 s1 t u) inp s0
    === runStatefulFn (pmSubst SNil s1 s1 t u) inp s0
  -- Slot 1 (pre = [Int], post = [])
  runStatefulFn (substFromDuoidal s1 s1 SNil t u) inp s0
    === runStatefulFn (pmSubst s1 s1 SNil t u) inp s0

prop_roundTripTrace :: Property
prop_roundTripTrace = property $ do
  x <- forAll genSmall
  y <- forAll genSmall
  let t = traceBinary (\a b -> (a + b, ["t"]))
      u = traceUnary (\a -> (a * 2, ["u"]))
      s1 = SCons SNil
      inp = HCons x (HCons y HNil)
  runTraceFn (substFromDuoidal SNil s1 s1 t u) inp
    === runTraceFn (pmSubst SNil s1 s1 t u) inp
  runTraceFn (substFromDuoidal s1 s1 SNil t u) inp
    === runTraceFn (pmSubst s1 s1 SNil t u) inp

prop_roundTripExcept :: Property
prop_roundTripExcept = property $ do
  x <- forAll genSmall
  y <- forAll genSmall
  let t = exceptBinary (\a b -> if a == b then Left "eq" else Right (a - b))
      u = exceptUnary (\a -> if a < 0 then Left "neg" else Right (a + 1))
      s1 = SCons SNil
      inp = HCons x (HCons y HNil)
  runExceptFn (substFromDuoidal SNil s1 s1 t u) inp
    === runExceptFn (pmSubst SNil s1 s1 t u) inp
  runExceptFn (substFromDuoidal s1 s1 SNil t u) inp
    === runExceptFn (pmSubst s1 s1 SNil t u) inp
