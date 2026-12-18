module

public import StressTensor.Ward.Finite
public import StressTensor.Contact.NoiseLeg
public import StressTensor.Contact.Expense

/-! All-orders shear comparison at the critical spin law. The local
detector is removed in the original joint experiment, using an odd
charge estimate on the single surviving close label. No separated kernel
or stress calibration is required in this comparison. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Contact (physicalBox TestBound enclosure coarseSide coarseCutoff coarse affineCut)
open StressTensor.Affine (strength spinLaw)
open UniqueCFT.Observation (L2Bound)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw} {W : WightmanFamily 2}
    {m : ℕ} {f : Fin m → RealTest} {H : Point 2 → Tensor} {Δ R K ω : ℝ}

theorem shear_zero (h : IsMagneticCFTLimit ν z μ W Δ) (o : Contact.Origin ν)
    (hω : 0 < ω) (hm : 3*ω < o.exponent*(1-ω))
    (hf : IsCompactFamily f) (hH : IsTensorTest H) (ht : ∀ x, (H x).trace = 0)
    (hw : TestBound H f R K) :
    Vanishes (fun y a => grid ν z f (2*R) (physical H) y a -
      affineCut ν z (coarse ν ω y) H f 0 a) := by
  have hR := hw.radius
  have hR' : 1 ≤ 2*R := by linarith
  have hK := zero_lt_one.trans_le hw.constant
  have hω₁ := Contact.noise_width hω o.exponent_pos hm
  have hω' : ω < 1/3 := by
    have hx : o.exponent ≤ 1/4 := min_le_right ..
    have hh := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hω₁.le)
    linarith only [hh,hm]
  let N := 4/ω
  have hN : 0 ≤ N := by unfold N; positivity
  have hN' : 3 < ω*N := by unfold N; rw [mul_div_cancel₀ _ hω.ne']; norm_num
  obtain ⟨B,hB,hb⟩ := Affine.raw_uniform ν hK hN
  obtain ⟨F,hF,hu⟩ := Affine.noisy_mass ν hK
  obtain ⟨C,_,he⟩ := envelope h (Nat.succ_pos m) hR' hK
  let G := removalCost m C
  have hG : 0 < G := removalCost_pos m C
  refine vanishes_iff.mpr fun ε hε => ?_
  have hp : 0 < ε/3 := by positivity
  have hs₁ := Contact.tail_expense hω hN' (mul_pos hB hG) hR hp
  have hs₂ := Contact.double_expense hω hω'
    (show 0 < max 1 (crowded m F C) from lt_max_of_lt_left zero_lt_one) hR hp
  have hs₃ := Contact.noise_leg_sum h o hω hm hf hH ht hR hF hp
  filter_upwards [self_mem_nhdsWithin,hs₁,hs₂,hs₃,
    (Contact.coarse_radius_small hω₁).eventually_le_const zero_lt_one,
    (Contact.coarse_cutoff_large hω).eventually (eventually_ge_atTop 4)]
    with y hy h₁ h₂ h₃ hr hM
  change 0 < y at hy
  have hs := (Contact.coarse_width_tendsto hy).comp tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin,h₁,h₂,h₃,he,hs.eventually hb,hs.eventually hu,
    tendsto_inv_nhdsGT_zero.eventually (Contact.coarse_size_large hy)]
    with a ha he₁ he₂ he₃ hev hb' hu' hh
  change 0 < a at ha
  let s := coarseSide y a⁻¹
  let M := coarseCutoff ω y
  let t := enclosure s M
  let D := physicalBox (2*R) a
  let T := physicalBox R a
  have hs' : Odd s := Contact.coarseSide_odd _ _
  have hM' : 1 ≤ M := le_trans (by norm_num : (1:ℝ) ≤ 4) hM
  have htm : a*t ≤ 1 := (Contact.enclosure_size ha hh hM').trans hr
  have hsn : s ≤ ⌊2*R/a⌋₊ := by
    refine Nat.le_floor ((le_div_iff₀' ha).mpr ?_)
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (enclosure_ge s hM')) ha.le).trans
      (htm.trans hR')
  have hen := hev s hs'.pos hsn
  have hv := (Envelope.removal ha hs'.pos hen (v := weights z a f)
    (fun i x _ => mesh_bound ha z hw.magnetic i x)).full
  have ha' (x : Site) (_ : x ∈ T) :
      L2Bound (spinLaw ν (translate x (Affine.domain s M)))
        (Affine.noisyCell ν s M x (H (latticePoint a x))) F :=
    hu' hs' M hM x _ (hw.tensor _)
  have hl := he₃ D (Quadratic.covers hw a ha) ha'
  have hcost : (s:ℝ)^(-3:ℝ) * T.card * (crowded m F C * ((a*t)^(9/4:ℝ))^2) ≤ ε/3 :=
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)) (by positivity)).trans he₂
  refine (finite_comparison hw ha hs'.pos hM' rfl rfl htm hb' ha' hv hen).trans ?_
  exact (add_le_add he₁ (add_le_add hcost hl)).trans_eq (by ring)

end StressTensor.Ward
end
