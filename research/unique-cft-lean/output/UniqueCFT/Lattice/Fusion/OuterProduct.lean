module

public import UniqueCFT.Lattice.Fusion.Target
public import UniqueCFT.Lattice.Signed.Determinant
import UniqueCFT.Lattice.Fusion.OuterMirror
import UniqueCFT.Lattice.Fusion.Leg.Uniform

/-!
# Four probe pairs on a common shell family

The two rows and two columns use one mass bound. This number also
dominates the mirror and leg estimates and is fixed before the error
is specified. The shell family can then be chosen independently of
which of the four pairs is evaluated.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open Filter Mixing QFTModel.Ising3D
open IsingI.BoxHit (density)

private theorem paired_dose (ν : CriticalState) (p : NormalizationTest)
    {l r : ℝ} {f g : RealTest} (hf : WindowTest l r f) (hg : WindowTest l r g) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∀ {C : ℝ}, K ≤ C →
      (∀ L : ℕ, ∑ i, boxDose ν p n f L i ≤ C / Real.sqrt (density ν n)) ∧
      (∀ L : ℕ, ∑ i, boxDose ν p n g L i ≤ C / Real.sqrt (density ν n)) := by
  obtain ⟨F,_,bf⟩ := window_box_dose ν p hf
  obtain ⟨G,_,bg⟩ := window_box_dose ν p hg
  refine ⟨max F G,?_⟩
  filter_upwards [bf,bg] with n h₁ h₂
  intro C hC
  exact ⟨fun L => (h₁ L).trans
    (div_le_div_of_nonneg_right ((le_max_left ..).trans hC) (Real.sqrt_nonneg _)),
    fun L => (h₂ L).trans
    (div_le_div_of_nonneg_right ((le_max_right ..).trans hC) (Real.sqrt_nonneg _))⟩

variable {ν : CriticalState}

theorem PairApproximation.quotient (hs : PairApproximation ν) : SinhQuotientApproximation ν := by
  intro p f g h k hf hg hh hk n m hn hm
  obtain ⟨A,ha⟩ := paired_dose ν p hf hg
  obtain ⟨B,hb⟩ := paired_dose ν p hh hk
  obtain ⟨K,_,hk'⟩ := outer_mirror ν
  obtain ⟨U,hU,hu⟩ := exists_leg_bounds ν
  let C := max (max A B) (max U K)
  have hA : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hB : B ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hU' : U ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hK : K ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC := hU.trans hU'
  refine ⟨20*C^3,one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hC),?_⟩
  intro ε hε
  obtain ⟨N,η,hη,hη',hp⟩ := hs C hC ε hε
  obtain ⟨D,_,hd⟩ := hu η hη N
  have ht := SignedPivot.far_tendsto hn hm
  filter_upwards [hn.eventually ha,ht.eventually hb,ht.eventually hk',hd n m hn hm]
    with j h₁ h₂ h₃ h₄
  obtain ⟨df,dg⟩ := h₁ hA
  obtain ⟨dh,dk⟩ := h₂ hB
  have hl := h₄.mono hU'
  have mh := h₃ hK hη hη' hl p hh
  have mk := h₃ hK hη hη' hl p hk
  have q := hp _ _ _ hl p
  obtain ⟨bf,bh,xfh⟩ := q f h hf hh df dh mh
  obtain ⟨_,bk,xfk⟩ := q f k hf hk df dk mk
  obtain ⟨bg,_,xgh⟩ := q g h hg hh dg dh mh
  obtain ⟨_,_,xgk⟩ := q g k hg hk dg dk mk
  exact ⟨_,_,_,_,bf,bg,bh,bk,xfh,xfk,xgh,xgk⟩

theorem PairApproximation.signed (hs : PairApproximation ν) : SignedDeterminant ν :=
  hs.quotient.signed

end UniqueCFT.Fusion
end
