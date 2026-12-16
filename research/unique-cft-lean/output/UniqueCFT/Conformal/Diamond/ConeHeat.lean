module

public import UniqueCFT.Conformal.Diamond.ConeFit

/-! A common modular domain for heat-regularized local vectors.
The decay constant may depend on the region but the real localization
boxes do not depend on the observable. The tail estimate retains only
the two vacuum norms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Fits

open QFTInfra.Foundation QFTInfra.WightmanAxiom GNS.Spectrum
open UniqueCFT.Modular Axes Set
open scoped Real

variable {R : WightmanFamily 2} {M N : VonNeumannAlgebra (GNS.space R)}
    (h : Fits M N) (h' : Fits M N.commutant)
    (k : Cyclic N (GNS.vacuum R)) (k' : Cyclic N.commutant (GNS.vacuum R))

include h h'

/-- The same positive exponent constant works at every regularization
time up to one. -/
theorem heat_tail : ∃ c : ℝ, 0 < c ∧ ∀ A ∈ M,
    HeatTail (localResolution k k' (automorphism k k')) (timeHeat R) (A (GNS.vacuum R))
      (max ‖A (GNS.vacuum R)‖ ‖star A (GNS.vacuum R)‖) c := by
  obtain ⟨d,L,hd,hL,hbox⟩ := h.double_edge h' 1 one_pos
  have hz : |(0:ℝ)| ≤ 1 := by norm_num
  let Q := localSplit k k' (automorphism k k')
  have hm : EdgeBound Q.minus (vacuumPairs N (GNS.vacuum R)) := local_edge k k'
  have hp : EdgeBound Q.plus (vacuumPairs N.commutant (GNS.vacuum R)) := commutant_edge k k'
  refine ⟨π * (intervalRate d L)^3, mul_pos Real.pi_pos (pow_pos (intervalRate_pos hd hL) _), ?_⟩
  intro A ha n t ht
  have he := hbox A ha 0 0 0 0 hz hz hz hz
  simp only [Axes.zero] at he
  let B := max ‖A (GNS.vacuum R)‖ ‖star A (GNS.vacuum R)‖
  have hs₁ := (heatTube R).bounded
    (show ‖A (GNS.vacuum R)‖ ≤ B from le_max_left _ _) 0
  have hs₂ := (heatTube R).bounded
    (show ‖star A (GNS.vacuum R)‖ ≤ B from le_max_right _ _) 0
  have hpos := hp.tube Q.plus_bound hs₁ hs₂ he.2 hd hL ht.1 ht.2 n
  have hneg := hm.tube Q.minus_bound hs₁ hs₂ he.1 hd hL ht.1 ht.2 n
  rw [Tube.orbit, (heatTube R).diagonal t ht.1 ht.2, one_mul, one_mul,
    (GNS.timeGroup R time).zero, one_apply_eq_self] at hpos hneg
  rw [Q.high_eq]
  exact (norm_add_le _ _).trans ((add_le_add hpos hneg).trans_eq (by unfold B; ring))

theorem heat_mem {A : GNS.space R →L[ℂ] GNS.space R} (ha : A ∈ M)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    (timeHeat R).T t (A (GNS.vacuum R)) ∈ (group (standard k k')).generatorDomain := by
  obtain ⟨_,hc,hb⟩ := h.heat_tail h' k k'
  have hm := ((hb A ha).fixed ((norm_nonneg _).trans (le_max_left _ _)) hc ht).graph.1
  exact mem_generatorDomain_of_hasDerivAt _ hm

end UniqueCFT.Diamond.Domain.Fits
end
