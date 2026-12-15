module Test.Duoidal.Premulticategory (tests) where

import Control.Category.Effectful
import Control.Category.Multicategory
import Control.Category.Premulticategory
import Control.Category.Duoidal.Context
import Hedgehog
import Hedgehog.Gen qualified as Gen
import Hedgehog.Range qualified as Range
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Hedgehog (testProperty)

tests :: TestTree
tests =
  testGroup
    "Chapter 4: Premulticategories, Centrality & Non-Commutativity"
    [ testProperty "StatefulFn satisfies left/right unitality & associativity (Def 4.1)" prop_statefulLaws
    , testProperty "TraceFn satisfies left/right unitality & associativity (Def 4.1)" prop_traceLaws
    , testProperty "ExceptFn satisfies left/right unitality & associativity (Def 4.1)" prop_exceptLaws
    , testProperty "embedPure is central: commutes with arbitrary StatefulFn (Def 4.2)" prop_pureCentralStateful
    , testProperty "embedPure is central: commutes with arbitrary TraceFn (Def 4.2)" prop_pureCentralTrace
    , testProperty "two non-commuting StatefulFn ops violate interchange (Example 4.7)" prop_statefulNonCommuting
    , testProperty "two TraceFn [String] ops observe substitution order" prop_traceNonCommuting
    , testProperty "two failing ExceptFn ops observe short-circuit order" prop_exceptNonCommuting
    ]

genSmall :: Gen Int
genSmall = Gen.int (Range.linear (-50) 50)

prop_statefulLaws :: Property
prop_statefulLaws = property $ do
  x <- forAll genSmall
  y <- forAll genSmall
  s0 <- forAll genSmall
  k1 <- forAll genSmall
  k2 <- forAll genSmall
  let u :: StatefulFn Int '[Int] Int
      u = statefulUnary (\a s -> (a + s, s + k1))
      v :: StatefulFn Int '[Int] Int
      v = statefulUnary (\a s -> (a * 2, s - k2))
      t :: StatefulFn Int '[Int, Int] Int
      t = statefulBinary (\a b s -> (a - b + s, s + 1))
      s1 = SCons SNil
      inp1 = HCons x HNil
      inp2 = HCons x (HCons y HNil)
  runStatefulFn (pmSubst SNil s1 SNil pmId u) inp1 s0 === runStatefulFn u inp1 s0
  runStatefulFn (pmSubst SNil s1 s1 t pmId) inp2 s0 === runStatefulFn t inp2 s0
  runStatefulFn (pmSubst s1 s1 SNil t pmId) inp2 s0 === runStatefulFn t inp2 s0
  let lhs = pmSubst SNil s1 s1 (pmSubst SNil s1 s1 t u) v
      rhs = pmSubst SNil s1 s1 t (pmSubst SNil s1 SNil u v)
  runStatefulFn lhs inp2 s0 === runStatefulFn rhs inp2 s0

prop_traceLaws :: Property
prop_traceLaws = property $ do
  x <- forAll genSmall
  y <- forAll genSmall
  let u = traceUnary (\a -> (a + 1, ["u"]))
      v = traceUnary (\a -> (a * 3, ["v"]))
      t = traceBinary (\a b -> (a + b, ["t"]))
      s1 = SCons SNil
      inp1 = HCons x HNil
      inp2 = HCons x (HCons y HNil)
  runTraceFn (pmSubst SNil s1 SNil pmId u) inp1 === runTraceFn u inp1
  runTraceFn (pmSubst SNil s1 s1 t pmId) inp2 === runTraceFn t inp2
  runTraceFn (pmSubst s1 s1 SNil t pmId) inp2 === runTraceFn t inp2
  let lhs = pmSubst SNil s1 s1 (pmSubst SNil s1 s1 t u) v
      rhs = pmSubst SNil s1 s1 t (pmSubst SNil s1 SNil u v)
  runTraceFn lhs inp2 === runTraceFn rhs inp2

prop_exceptLaws :: Property
prop_exceptLaws = property $ do
  x <- forAll genSmall
  y <- forAll genSmall
  let u = exceptUnary (\a -> if a == 0 then Left "u0" else Right (a + 1))
      v = exceptUnary (\a -> if a < -40 then Left "vlow" else Right (a + 2))
      t = exceptBinary (\a b -> if a + b == 0 then Left "sum0" else Right (a + b))
      s1 = SCons SNil
      inp1 = HCons x HNil
      inp2 = HCons x (HCons y HNil)
  runExceptFn (pmSubst SNil s1 SNil pmId u) inp1 === runExceptFn u inp1
  runExceptFn (pmSubst SNil s1 s1 t pmId) inp2 === runExceptFn t inp2
  runExceptFn (pmSubst s1 s1 SNil t pmId) inp2 === runExceptFn t inp2
  let lhs = pmSubst SNil s1 s1 (pmSubst SNil s1 s1 t u) v
      rhs = pmSubst SNil s1 s1 t (pmSubst SNil s1 SNil u v)
  runExceptFn lhs inp2 === runExceptFn rhs inp2

prop_pureCentralStateful :: Property
prop_pureCentralStateful = property $ do
  x <- forAll genSmall
  y <- forAll genSmall
  s0 <- forAll genSmall
  k <- forAll genSmall
  let p :: StatefulFn Int '[Int] Int
      p = embedPure (pureUnary (+ k))
      e :: StatefulFn Int '[Int] Int
      e = statefulUnary (\a s -> (a + s, s * 3 + 1))
      t :: StatefulFn Int '[Int, Int] Int
      t = statefulBinary (\a b s -> (a * b + s, s + 5))
      s1 = SCons SNil
      pThenE = pmSubst s1 s1 SNil (pmSubst SNil s1 s1 t p) e
      eThenP = pmSubst SNil s1 s1 (pmSubst s1 s1 SNil t e) p
      inp = HCons x (HCons y HNil)
  runStatefulFn pThenE inp s0 === runStatefulFn eThenP inp s0

prop_pureCentralTrace :: Property
prop_pureCentralTrace = property $ do
  x <- forAll genSmall
  y <- forAll genSmall
  k <- forAll genSmall
  let p :: TraceFn [String] '[Int] Int
      p = embedPure (pureUnary (* k))
      e :: TraceFn [String] '[Int] Int
      e = traceUnary (\a -> (a + 1, ["eff"]))
      t :: TraceFn [String] '[Int, Int] Int
      t = traceBinary (\a b -> (a - b, ["body"]))
      s1 = SCons SNil
      pThenE = pmSubst s1 s1 SNil (pmSubst SNil s1 s1 t p) e
      eThenP = pmSubst SNil s1 s1 (pmSubst s1 s1 SNil t e) p
      inp = HCons x (HCons y HNil)
  runTraceFn pThenE inp === runTraceFn eThenP inp

prop_statefulNonCommuting :: Property
prop_statefulNonCommuting = property $ do
  x <- forAll genSmall
  y <- forAll genSmall
  s0 <- forAll (Gen.int (Range.linear 1 50))
  let u = statefulUnary (\a s -> (a, s + 1))
      v = statefulUnary (\b s -> (b, s * 2))
      t = statefulBinary (\a b s -> (a + b, s))
      s1 = SCons SNil
      uThenV = pmSubst s1 s1 SNil (pmSubst SNil s1 s1 t u) v
      vThenU = pmSubst SNil s1 s1 (pmSubst s1 s1 SNil t v) u
      inp = HCons x (HCons y HNil)
  snd (runStatefulFn uThenV inp s0) /== snd (runStatefulFn vThenU inp s0)

prop_traceNonCommuting :: Property
prop_traceNonCommuting = property $ do
  x <- forAll genSmall
  y <- forAll genSmall
  let u = traceUnary (\a -> (a, ["U"]))
      v = traceUnary (\b -> (b, ["V"]))
      t = traceBinary (\a b -> (a + b, ["T"]))
      s1 = SCons SNil
      vFirst = pmSubst s1 s1 SNil (pmSubst SNil s1 s1 t u) v
      uFirst = pmSubst SNil s1 s1 (pmSubst s1 s1 SNil t v) u
      inp = HCons x (HCons y HNil)
  snd (runTraceFn vFirst inp) === ["V", "U", "T"]
  snd (runTraceFn uFirst inp) === ["U", "V", "T"]

prop_exceptNonCommuting :: Property
prop_exceptNonCommuting = property $ do
  x <- forAll genSmall
  y <- forAll genSmall
  let u :: ExceptFn String '[Int] Int
      u = exceptUnary (const (Left "errU"))
      v :: ExceptFn String '[Int] Int
      v = exceptUnary (const (Left "errV"))
      t :: ExceptFn String '[Int, Int] Int
      t = exceptBinary (\a b -> Right (a + b))
      s1 = SCons SNil
      vFirst = pmSubst s1 s1 SNil (pmSubst SNil s1 s1 t u) v
      uFirst = pmSubst SNil s1 s1 (pmSubst s1 s1 SNil t v) u
      inp = HCons x (HCons y HNil)
  runExceptFn vFirst inp === Left "errV"
  runExceptFn uFirst inp === Left "errU"
