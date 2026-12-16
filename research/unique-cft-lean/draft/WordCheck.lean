import UniqueCFT.Entropy.Word

open UniqueCFT.Entropy.PulseWord

#check Locality.block_eq_periods
#print axioms Locality.swapCost_append
#print axioms Locality.swapCost_affine
#print axioms Locality.score_block
#print axioms Quadratic.growth
#print axioms Locality.palindrome_eq
#print axioms Locality.block_eq_periods

example {J : List Bool → ℝ} (h : Locality J) (hg : Quadratic J) (m : ℕ) :
    J (List.replicate m true ++ List.replicate (2 * m) false ++ List.replicate m true) =
      J (List.replicate m [true, false, false, true]).flatten :=
  h.block_eq_periods hg.growth m
