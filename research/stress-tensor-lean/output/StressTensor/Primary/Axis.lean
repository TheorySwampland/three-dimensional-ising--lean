module

public import StressTensor.Primary.InvertPair

/-! Transfer of the shear along a radius by comparing opposite shifts of
the two magnetic centers. No derivative of the fusion remainder is taken. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary

open Filter Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint
open StressTensor.Conservation
open UniqueCFT (radius_sq_eq_dotProduct radius_pos_of_ne)
open UniqueCFT.Kelvin (inv)
open scoped Topology

variable {k m : ℕ} {Δ c : ℝ} {K : MixedKernel} {x : Config 2 k} {y : Config 2 m}
    {p e f : Point 2} {r : ℝ} {Q : Tensor}

variable {s t : ℝ} {u v : Point 2}

private theorem inv_ray (hs : 0 < s) (hu : radius u = 1) :
    inv (s⁻¹ • u) = s • u := by
  rw [UniqueCFT.Kelvin.inv, radius_sq_eq_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, ← radius_sq_eq_dotProduct, hu, smul_smul]
  congr 1
  field_simp

private theorem along_ray (hs : 0 < s) (hu : radius u = 1)
    (h : IsSeparated (Fin.cons (s⁻¹ • u) x) y) :
    IsSeparated (Fin.cons (s • u) (inv ∘ x)) (inv ∘ y) := by
  have hi := head_invert h
  rw [inv_ray hs hu] at hi
  exact hi

theorem axial_shear (hi : Inverts Δ K k) (hS : Similar Δ K k)
    (hr : Regular K) (hz : Small Δ K) (hf : Fusion Δ K c) (hc : c ≠ 0)
    (hs : 0 < s) (hu : radius u = 1) (hv : radius v = 1) (hd : u ⬝ᵥ v = 0)
    (h : IsSeparated (Fin.cons (s⁻¹ • u) x) y)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0) (A : Fin k → Tensor) :
    head K (inv ∘ x) (inv ∘ y) (rotated x A) (s • u) (shear u v) =
      (s⁻¹)^6 * jac Δ x y * head K x y A (s⁻¹ • u) (shear u v) := by
  have h' := along_ray hs hu h
  have hs₀ : ContinuousAt (fun a : ℝ => a⁻¹ • u) s := (continuousAt_id.inv₀ hs.ne').smul
    continuousAt_const
  have hs₁ : ContinuousAt (fun a : ℝ => a • u) s := continuousAt_id.smul continuousAt_const
  let L := fun a : ℝ => jac Δ x y * ((a⁻¹)^3 * (c * head K x y A (a⁻¹ • u) (shear u v)))
  let M := fun a : ℝ => a^3 * (c *
    head K (inv ∘ x) (inv ∘ y) (rotated x A) (a • u) (shear u v))
  have hL : ContinuousAt L s := by
    have hh := (hr.head_cont h A (shear u v)).comp (f := fun a : ℝ => a⁻¹ • u) (x := s) hs₀
    exact continuousAt_const.mul (((continuousAt_id.inv₀ hs.ne').pow 3).mul
      (continuousAt_const.mul hh))
  have hM : ContinuousAt M s := by
    have hh := (hr.head_cont h' (rotated x A) (shear u v)).comp
      (f := fun a : ℝ => a • u) (x := s) hs₁
    exact (continuousAt_id.pow 3).mul (continuousAt_const.mul hh)
  have hm : L s = M s := by
    refine aperture_comparison hs (hr.reading hs h' hu (rotated x A) Δ)
      (hr.reading hs h' hv (rotated x A) Δ) hL hM ?_ ?_ ?_
    · filter_upwards [Ioi_mem_nhds hs, hs₀.eventually (head_eventually h)] with a ha ha'
      exact hi.wide_limit hf ha hu hv hd ha' hx hy A
    · filter_upwards [Ioi_mem_nhds hs, hs₁.eventually (head_eventually h')] with a ha ha'
      exact hf.at_scale ha ha' hu hv hd (rotated x A)
    · filter_upwards [Ioi_mem_nhds hs, hs₁.eventually (head_eventually h')] with a ha ha'
      exact hz.at_scale hS ha ha' hu (rotated x A)
  dsimp only [L,M] at hm
  field_simp at hm ⊢
  linarith

private theorem same_dyad (hu : radius u = 1) (he : radius e = 1) (h : ∃ r : ℝ, u = r • e) :
    vecMulVec u u = vecMulVec e e := by
  obtain ⟨a,rfl⟩ := h
  have h₁ : a * a = 1 := by
    have hh := radius_sq_eq_dotProduct (a • e)
    rw [hu, one_pow, smul_dotProduct, dotProduct_smul, ← radius_sq_eq_dotProduct,
      he, one_pow, smul_eq_mul, smul_eq_mul, mul_one] at hh
    exact hh.symm
  rw [smul_vecMulVec, vecMulVec_smul, smul_smul, h₁, one_smul]

theorem axial (hi : Inverts Δ K k) (hS : Similar Δ K k)
    (hr : Regular K) (hz : Small Δ K) (hf : Fusion Δ K c) (hc : c ≠ 0)
    (hs : IsSymmetricTraceless K) : Axial Δ K k := by
  intro m x y p h hp hx hy A e he hor
  let u := (radius p)⁻¹ • p
  have hrp := radius_pos_of_ne _ hp
  have hu : radius u = 1 := by
    apply (sq_eq_sq₀ (show 0 ≤ radius u from Real.sqrt_nonneg _) zero_le_one).mp
    unfold u
    rw [radius_sq_eq_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← radius_sq_eq_dotProduct]
    field_simp
  let L : Tensor →ₗ[ℝ] ℝ := {
    toFun := fun H => head K (inv ∘ x) (inv ∘ y) (rotated x A) (inv p) H -
      radius p ^ 6 * jac Δ x y * head K x y A p H
    map_add' := fun B C => by simp only [head_add]; ring
    map_smul' := fun a B => by simp only [head_smul, RingHom.id_apply, smul_eq_mul]; ring
  }
  have hL : L 1 = 0 := by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, head_one hs h, mul_zero, sub_zero]
    exact head_one hs (head_invert h) _
  have hv : ((radius p)⁻¹)⁻¹ • u = p := by
    unfold u
    rw [inv_inv, smul_inv_smul₀ hrp.ne']
  have hu' : (radius p)⁻¹ • u = inv p := by
    rw [← inv_ray (inv_pos.mpr hrp) hu, hv]
  have hz' (v : Point 2) (hv' : radius v = 1) (hd : u ⬝ᵥ v = 0) :
      L (shear u v) = 0 := by
    have hsep : IsSeparated (Fin.cons (((radius p)⁻¹)⁻¹ • u) x) y := hv.symm ▸ h
    have ht := axial_shear hi hS hr hz hf hc (inv_pos.mpr hrp) hu hv' hd hsep hx hy A
    rw [hu',hv,inv_inv] at ht
    exact sub_eq_zero.mpr ht
  have hn := normal_zero L hL hu hz'
  have hfinal : L (vecMulVec e e) = 0 := by
    rcases hor with ⟨a,ha⟩ | hd
    · rw [← same_dyad hu he ⟨(radius p)⁻¹ * a, by
        unfold u; rw [← smul_smul, ← ha]⟩]
      exact hn
    have hd' : u ⬝ᵥ e = 0 := by rw [show u = _ from rfl, smul_dotProduct, hd, smul_zero]
    have h₁ := hz' e he hd'
    rw [shear, map_sub, hn, zero_sub, neg_eq_zero] at h₁
    exact h₁
  exact sub_eq_zero.mp hfinal

end StressTensor.Primary
end
