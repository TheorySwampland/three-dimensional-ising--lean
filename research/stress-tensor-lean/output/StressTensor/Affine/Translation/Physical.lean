module

public import StressTensor.Affine.Translation.Main
public import StressTensor.Contact.CoarseScale
public import StressTensor.Ward.Limit
public import StressTensor.Magnetic
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit
import UniqueCFT.Lattice.Report.Response.Block.Window

/-! Fixed physical width and magnetic normalization. The scale limit
uses the actual witness z and all positive real meshes. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Response (arm arm_pos)
open UniqueCFT.Report.Response.Block (test_lipschitz slope)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open Contact (coarseSide coarseSide_pos coarse_width_tendsto physicalBox)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} {W : WightmanFamily 2} {Δ R h η : ℝ} {m : ℕ}

theorem bounded_family (f : Fin m → RealTest) :
    ∃ M : ℝ, 0 < M ∧ (∀ i x, |f i x| ≤ M) ∧
      (∀ i x y, |f i x - f i y| ≤ M * dist x y) := by
  let L := fun i => max (SchwartzMap.seminorm ℝ 0 0 (f i)) (slope (f i) : ℝ)
  obtain ⟨B,hB⟩ := (Set.finite_range L).bddAbove
  have he (i) : L i ≤ max 1 B := (hB (Set.mem_range_self i)).trans (le_max_right _ _)
  refine ⟨max 1 B,lt_max_of_lt_left zero_lt_one,?_,?_⟩
  · intro i x
    rw [← Real.norm_eq_abs]
    exact (SchwartzMap.norm_le_seminorm ℝ (f i) x).trans ((le_max_left _ _).trans (he i))
  intro i x y
  rw [← Real.dist_eq]
  exact ((test_lipschitz (f i)).dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (he i)) dist_nonneg)

theorem arm_bound (hc : IsMagneticCFTLimit ν z μ W Δ) (hR : 0 < R) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, (z a : ℝ)*arm ν ⌊R/a⌋₊ ≤ L := by
  have ht := (axial_limit hc.1.1 hc.2.1.nonzero hc.2.2.1 hR (v := fun _ => R) tendsto_const_nhds).sqrt
  have hu : Tendsto (fun a : ℝ => (z a : ℝ)*arm ν ⌊R/a⌋₊) (𝓝[>] 0)
      (𝓝 (Real.sqrt (R^(-2*Δ)))) := by
    refine ht.congr fun a => ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (z a).property.le]
    rfl
  exact ⟨_,show 0 < Real.sqrt (R^(-2*Δ))+1 by positivity,hu.eventually_le_const (lt_add_one _)⟩

abbrev width (h a : ℝ) := coarseSide h a⁻¹
abbrev radius (R a : ℝ) : ℕ := ⌊R/a⌋₊
abbrev weights (z : ℝ → NormalizationFactor) (a : ℝ) (f : Fin m → RealTest) :=
  fun i => Ward.meshWeight z a (f i)

theorem width_limit (hh : 0 < h) : Tendsto (width h) (𝓝[>] 0) atTop :=
  (coarse_width_tendsto hh).comp tendsto_inv_nhdsGT_zero

theorem mesh_geometry (hR : 1 ≤ R) (hh : 0 < h) (hh' : h < 1) (hη : 0 < η) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ width h a ≤ radius R a ∧
      (radius R a:ℝ)/width h a ≤ (width h a:ℝ)^η ∧
      (radius R a:ℝ)/width h a ≤ 2*R/h ∧
      h/2 ≤ a*(width h a:ℝ) ∧ a*(width h a:ℝ) ≤ 2 := by
  have hpos := zero_lt_one.trans_le hR
  have hgap := sub_pos.mpr (hh'.trans_le hR)
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (width_limit hh)
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_inv_nhdsGT_zero.const_mul_atTop hh).eventually (eventually_ge_atTop 2),
    (tendsto_inv_nhdsGT_zero.const_mul_atTop hgap).eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop hη).comp ht).eventually (eventually_ge_atTop (2*R/h))]
      with a ha hf hg hp
  change 0 < a at ha
  have hs : 0 < (width h a:ℝ) := by exact_mod_cast coarseSide_pos h a⁻¹
  have hu := (abs_le.mp (Unit.oddWidth_distance (show 0 ≤ h*a⁻¹ by positivity))).2
  have hsn : width h a ≤ radius R a := by
    apply Nat.le_floor
    rw [div_eq_mul_inv]
    change 1 ≤ (R-h)*a⁻¹ at hg
    unfold width coarseSide
    linarith
  have hl : h/2 ≤ a*(width h a:ℝ) := by
    have hf' : 2 ≤ h*a⁻¹ := hf
    rw [← div_le_iff₀' ha, div_right_comm, div_eq_mul_inv h a]
    exact (Contact.coarseSide_bounds hf').1
  have hx : a*(width h a:ℝ) ≤ 2 := by
    have h' : (width h a:ℝ) ≤ 2*(h*a⁻¹) := (Contact.coarseSide_bounds hf).2
    refine (mul_le_mul_of_nonneg_left h' ha.le).trans ?_
    rw [show a*(2*(h*a⁻¹)) = 2*h by field_simp]
    linarith
  have hn : a*(radius R a:ℝ) ≤ R := (le_div_iff₀' ha).mp (Nat.floor_le (by positivity))
  have hm : (radius R a:ℝ)/width h a ≤ 2*R/h := by
    rw [div_le_div_iff₀ hs hh]
    apply le_of_mul_le_mul_left _ ha
    nlinarith only [mul_le_mul_of_nonneg_right hn hh.le, mul_le_mul_of_nonneg_left hl hpos.le]
  exact ⟨ha, hsn, hm.trans hp, hm, hl, hx⟩

theorem mesh_weights (hc : IsMagneticCFTLimit ν z μ W Δ) (hR : 1 ≤ R)
    (hh : 0 < h) (hh' : h < 1) (f : Fin m → RealTest) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ B : ℝ, 0 < B ∧
      B * (radius R a:ℝ)^3 * arm ν (radius R a) ≤ P ∧
      (∀ i x, |weights z a f i x| ≤ B) ∧
      (∀ i x y, |weights z a f i x - weights z a f i y| ≤
        B * (latticeRadius (x-y):ℝ) / width h a) := by
  have hpos := zero_lt_one.trans_le hR
  obtain ⟨M,hm,hf,hl⟩ := bounded_family f
  obtain ⟨L,hL,hA⟩ := arm_bound hc hpos
  refine ⟨L*(2*M)*R^3,by positivity,?_⟩
  filter_upwards [hA,mesh_geometry hR hh hh' zero_lt_one] with a hb hg
  obtain ⟨ha,_,_,_,_,hs⟩ := hg
  have hz := (z a).property
  have hs' : 0 < (width h a:ℝ) := by exact_mod_cast coarseSide_pos h a⁻¹
  have hn : a*(radius R a:ℝ) ≤ R := (le_div_iff₀' ha).mp (Nat.floor_le (by positivity))
  refine ⟨(z a:ℝ)*a^3*(2*M),by positivity,?_,?_,?_⟩
  · refine (le_of_eq (by ring : (z a:ℝ)*a^3*(2*M)*(radius R a:ℝ)^3*arm ν (radius R a) =
      ((z a:ℝ)*arm ν (radius R a))*(2*M)*(a*(radius R a:ℝ))^3)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right hb (by positivity))
      (pow_le_pow_left₀ (by positivity) hn 3) (by positivity) (by positivity)
  · intro i x
    rw [weights, Ward.meshWeight, abs_mul, abs_of_pos (show 0 < (z a:ℝ)*a^3 by positivity)]
    exact mul_le_mul_of_nonneg_left ((hf i _).trans (by linarith)) (by positivity)
  intro i x y
  simp only [weights, Ward.meshWeight, ← mul_sub, abs_mul,
    abs_of_pos (show 0 < (z a:ℝ)*a^3 by positivity)]
  refine (mul_le_mul_of_nonneg_left (hl i _ _) (by positivity : 0 ≤ (z a:ℝ)*a^3)).trans ?_
  rw [UniqueCFT.Observation.site_distance ha, le_div_iff₀ hs']
  exact (le_of_eq (by ring : (z a:ℝ)*a^3*(M*(a*(latticeRadius (x-y):ℝ)))*(width h a:ℝ) =
    ((z a:ℝ)*a^3*M*(latticeRadius (x-y):ℝ))*(a*width h a))).trans
      ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring))

end StressTensor.Affine.Translation
end
