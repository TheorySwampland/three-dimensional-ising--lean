module

public import UniqueCFT.Conformal.Domain.FutureGraph
public import UniqueCFT.Conformal.Spectrum.Translation
public import UniqueCFT.Field.Spectrum.TimeShift

/-! The physical future cone. Negative time displacements act on
its commutant, and any compact test moves into this cone after a
sufficiently large positive time translation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open QFTModel.Ising3D GNS.Spectrum Filter UniqueCFT.Geometry

abbrev futureAlgebra (R : WightmanFamily 2) := Edge.localAlg R (openFutureCone 2)

theorem future_add_time {x : Point 2} (hx : x ∈ openFutureCone 2)
    {t : ℝ} (ht : 0 ≤ t) : x + t • Diamond.time ∈ openFutureCone 2 := by
  have hq := hx.2
  simp [square_eq,Fin.sum_univ_two] at hq
  simp [openFutureCone,square_eq,Diamond.time,Fin.sum_univ_two]
  exact ⟨add_pos_of_pos_of_nonneg hx.1 ht,
    hq.trans_le (pow_le_pow_left₀ hx.1.le (le_add_of_nonneg_right ht) 2)⟩

theorem future_of_speed {x : Point 2} {t : ℝ} (ht : speed x < t) :
    x + t • Diamond.time ∈ openFutureCone 2 := by
  have h : Real.sqrt (x 1 ^ 2 + x 2 ^ 2) < x 0 + t := by
    unfold speed at ht
    linarith [neg_le_abs (x 0)]
  have hq := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [Real.sq_sqrt (by positivity)] at hq
  simp [openFutureCone,square_eq,Diamond.time,Fin.sum_univ_two]
  exact ⟨lt_of_le_of_lt (Real.sqrt_nonneg _) h,hq⟩

theorem eventually_shift_future {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    ∀ᶠ t : ℝ in atTop, Edge.Supported (openFutureCone 2) (GNS.shift (t • Diamond.time) f) := by
  have hs : Continuous speed := by unfold speed; fun_prop
  obtain ⟨b,hb⟩ := ((show IsCompact (tsupport (⇑f)) from hf).image hs).bddAbove
  filter_upwards [eventually_gt_atTop b] with t ht
  refine ⟨hf.comp_homeomorph (Homeomorph.subRight (t • Diamond.time)),fun x hx => ?_⟩
  have h := (Wick.shift_support f _ x).mp hx
  have h' : speed (x - t • Diamond.time) < t := (hb ⟨_,h,rfl⟩).trans_lt ht
  simpa only [sub_add_cancel] using future_of_speed h'

theorem future_past_stable (R : WightmanFamily 2) :
    PastStable (Edge.clock R) (futureAlgebra R) := by
  intro t ht X hX
  let U := GNS.translationUnitary R (t • Diamond.time)
  have hi : futureAlgebra R ≤ Wedge.conjugate U (futureAlgebra R) := by
    unfold U futureAlgebra
    rw [Edge.localAlg_translation]
    apply Edge.localAlg_mono
    intro x hx
    exact ⟨_,future_add_time hx (neg_nonneg.mpr ht),by simp [neg_smul]⟩
  have hY : U.conjStarAlgEquiv X ∈ (Wedge.conjugate U (futureAlgebra R)).commutant := by
    rw [Wedge.conjugate_commutant,Wedge.mem_conjugate,StarAlgEquiv.symm_apply_apply]
    exact hX
  have hZ : U.conjStarAlgEquiv X ∈ (futureAlgebra R).commutant :=
    VonNeumannAlgebra.mem_commutant_iff.mpr fun A hA =>
      VonNeumannAlgebra.mem_commutant_iff.mp hY A (hi hA)
  change (GNS.translation R (t • Diamond.time)).comp
    (X.comp (GNS.translation R ((-t) • Diamond.time))) ∈ _
  rw [neg_smul]
  exact hZ

end UniqueCFT.Magnetic
end
