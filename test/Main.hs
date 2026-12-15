module Main (main) where

import Test.Duoidal.Algebra qualified as Algebra
import Test.Duoidal.Arrow qualified as Arrow
import Test.Duoidal.Equivalence qualified as Equivalence
import Test.Duoidal.Premulticategory qualified as Premulticategory
import Test.Tasty (defaultMain, testGroup)

main :: IO ()
main =
  defaultMain $
    testGroup
      "duoidal-effects (arXiv:2504.10314)"
      [ Arrow.tests
      , Premulticategory.tests
      , Equivalence.tests
      , Algebra.tests
      ]
