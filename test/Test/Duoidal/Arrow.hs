module Test.Duoidal.Arrow (tests) where

import Control.Category.Duoidal.Arrow
import Hedgehog
import Hedgehog.Gen qualified as Gen
import Hedgehog.Range qualified as Range
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Hedgehog (testProperty)

tests :: TestTree
tests =
  testGroup
    "Chapter 5: Duoidal Arrow Category ([->, Set], x, [])"
    [ testProperty "funny tensor pushout glues pure diagonal" prop_pushoutDiagonal
    , testProperty "bimapFunny preserves identity & composition" prop_bimapFunnyFunctor
    , testProperty "funnySym is an involution & commutative square (Prop 5.9)" prop_funnySymInvolution
    , testProperty "funnyToProd is a commutative square (Lemma 5.2)" prop_funnyToProdSquare
    , testProperty "duoidal interchange zeta is a commutative square (Prop 5.5)" prop_interchangeSquare
    , testProperty "duoidal interchange zeta is natural in all 4 args (Def 5.4)" prop_interchangeNatural
    ]

-- Injective arrow: pure Int embeds as Right into Either String Int.
intArrow :: ArrowObj Int (Either String Int)
intArrow = ArrowObj Right

genInt :: Gen Int
genInt = Gen.int (Range.linear (-100) 100)

genEff :: Gen (Either String Int)
genEff =
  Gen.choice
    [ Left <$> Gen.element ["errA", "errB", "io"]
    , Right <$> genInt
    ]

genFunny :: Gen (Funny1 Int (Either String Int) Int (Either String Int))
genFunny =
  Gen.choice
    [ LeftPure <$> genInt <*> genEff
    , RightPure <$> genEff <*> genInt
    ]

eqIntFunny
  :: Funny1 Int (Either String Int) Int (Either String Int)
  -> Funny1 Int (Either String Int) Int (Either String Int)
  -> Bool
eqIntFunny = eqFunnyByProd intArrow intArrow

prop_pushoutDiagonal :: Property
prop_pushoutDiagonal = property $ do
  x <- forAll genInt
  y <- forAll genInt
  let lhs = LeftPure x (embed intArrow y)
      rhs = RightPure (embed intArrow x) y
  assert $ eqIntFunny lhs rhs

prop_bimapFunnyFunctor :: Property
prop_bimapFunnyFunctor = property $ do
  v <- forAll genFunny
  k1 <- forAll genInt
  k2 <- forAll genInt
  let f = ArrowHom (+ k1) (fmap (+ k1))
      g = ArrowHom (* k2) (fmap (* k2))
      h = ArrowHom (\n -> n - 3) (fmap (\n -> n - 3))
      k = ArrowHom (+ 7) (fmap (+ 7))
  assert $ eqIntFunny (map1 (bimapFunny arrowId arrowId) v) v
  assert $
    eqIntFunny
      (map1 (bimapFunny (arrowComp h f) (arrowComp k g)) v)
      (map1 (arrowComp (bimapFunny h k) (bimapFunny f g)) v)

prop_funnySymInvolution :: Property
prop_funnySymInvolution = property $ do
  v <- forAll genFunny
  x <- forAll genInt
  y <- forAll genInt
  assert $ eqIntFunny (map1 (arrowComp funnySym funnySym) v) v
  -- Must hold under pushout quotient equality (not syntactic Eq!)
  assert $
    isCommutativeSquareBy
      eqIntFunny
      (arrowFunny intArrow intArrow)
      (arrowFunny intArrow intArrow)
      funnySym
      (x, y)

prop_funnyToProdSquare :: Property
prop_funnyToProdSquare = property $ do
  x <- forAll genInt
  y <- forAll genInt
  assert $
    isCommutativeSquare
      (arrowFunny intArrow intArrow)
      (arrowProd intArrow intArrow)
      (funnyToProd intArrow intArrow)
      (x, y)

prop_interchangeSquare :: Property
prop_interchangeSquare = property $ do
  a <- forAll genInt
  b <- forAll genInt
  c <- forAll genInt
  d <- forAll genInt
  let lhsObj = arrowFunny (arrowProd intArrow intArrow) (arrowProd intArrow intArrow)
      rhsObj = arrowProd (arrowFunny intArrow intArrow) (arrowFunny intArrow intArrow)
      eqPair (p1, p2) (q1, q2) = eqIntFunny p1 q1 && eqIntFunny p2 q2
  assert $ isCommutativeSquareBy eqPair lhsObj rhsObj interchange ((a, b), (c, d))

prop_interchangeNatural :: Property
prop_interchangeNatural = property $ do
  k1 <- forAll genInt
  k2 <- forAll genInt
  k3 <- forAll genInt
  k4 <- forAll genInt
  let fa = ArrowHom (+ k1) (fmap (+ k1))
      fb = ArrowHom (+ k2) (fmap (+ k2))
      fc = ArrowHom (+ k3) (fmap (+ k3))
      fd = ArrowHom (+ k4) (fmap (+ k4))
  branch <-
    forAll $
      Gen.choice
        [ LeftPure <$> ((,) <$> genInt <*> genInt) <*> ((,) <$> genEff <*> genEff)
        , RightPure <$> ((,) <$> genEff <*> genEff) <*> ((,) <$> genInt <*> genInt)
        ]
  let (l1, l2) = map1 (arrowComp interchange (bimapFunny (bimapProd fa fb) (bimapProd fc fd))) branch
      (r1, r2) = map1 (arrowComp (bimapProd (bimapFunny fa fc) (bimapFunny fb fd)) interchange) branch
  assert $ eqIntFunny l1 r1 && eqIntFunny l2 r2
