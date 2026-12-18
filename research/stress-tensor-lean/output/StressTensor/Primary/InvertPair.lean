module

public import StressTensor.Primary.Slice
public import StressTensor.Primary.Cocycle.End

/-! Under inversion a longitudinal and a transverse magnetic pair have
exactly the same relative aperture as the original pairs. Their centers
shift in opposite directions along the normal. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary

open Filter Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint
open StressTensor.Conservation
open UniqueCFT (radius_sq_eq_dotProduct radius_pos_of_ne)
open UniqueCFT.Kelvin (inv inv_bijective inv_eq_zero inv_inv)
open scoped Topology

variable {k m : ℕ} {Δ c : ℝ} {K : MixedKernel} {x : Config 2 k} {y : Config 2 m}
    {p e f : Point 2} {r : ℝ} {Q : Tensor}

variable {s t : ℝ} {u v : Point 2}

theorem jac_pair (Δ : ℝ) (x : Config 2 k) (y : Config 2 m) (a b : Point 2) :
    jac Δ x (Fin.cons a (Fin.cons b y)) =
      (radius a * radius b)^(2*Δ) * jac Δ x y := by
  rw [Real.mul_rpow (show 0 ≤ radius a from Real.sqrt_nonneg _) (show 0 ≤ radius b from Real.sqrt_nonneg _)]
  simp only [jac, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

theorem Inverts.pair_eq (hi : Inverts Δ K k)
    (h : IsSeparated x (Fin.cons (p + r • e) (Fin.cons (p - r • e) y)))
    (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0) (A : Fin k → Tensor)
    (p' e' : Point 2) {r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hl : inv (p + r • e) = p' + r' • e') (hu : inv (p - r • e) = p' - r' • e')
    (hc : radius (p + r • e) * radius (p - r • e) * r' = r) :
    pair Δ K (inv ∘ x) (inv ∘ y) (rotated x A) p' e' r' =
      jac Δ x y * pair Δ K x y A p e r := by
  have hn : ∀ j, (Fin.cons (p + r • e) (Fin.cons (p - r • e) y) : Config 2 (m+2)) j ≠ 0 := by
    intro j
    cases j using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      intro he
      rw [he, show radius 0 = 0 by simp [radius], zero_mul, zero_mul] at hc
      exact hr.ne hc
    | succ j =>
      rw [Fin.cons_succ]
      cases j using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        intro he
        rw [he, show radius 0 = 0 by simp [radius], mul_zero, zero_mul] at hc
        exact hr.ne hc
      | succ j => exact hy j
  have hbase : IsSeparated x y := by
    obtain ⟨hi',hj,hij⟩ := separated_iff.mp h
    rw [Fin.cons_injective_iff, Fin.cons_injective_iff] at hj
    exact separated_iff.mpr ⟨hi',hj.2.2,fun i j => hij i j.succ.succ⟩
  have hh := hi _ _ h A hx hn
  rw [Fin.comp_cons, Fin.comp_cons, hl, hu, jac_pair] at hh
  have hw : (2*r')^(2*Δ) * (radius (p+r • e) * radius (p-r • e))^(2*Δ) =
      (2*r)^(2*Δ) := by
    rw [← Real.mul_rpow (by positivity)
      (mul_nonneg (show 0 ≤ radius (p+r • e) from Real.sqrt_nonneg _) (show 0 ≤ radius (p-r • e) from Real.sqrt_nonneg _)), mul_assoc,
      mul_comm r', hc]
  rw [pair,pair,hh,hi _ _ hbase A hx hy]
  linear_combination jac Δ x y * K k (m+2) x (Fin.cons (p+r • e)
    (Fin.cons (p-r • e) y)) A * hw

theorem neg_radius (u : Point 2) : radius (-u) = radius u := by simp [radius]

theorem Inverts.wide (hi : Inverts Δ K k) (hs : 0 < s) (hu : radius u = 1)
    (hv : radius v = 1) (hd : u ⬝ᵥ v = 0)
    (h : IsSeparated (Fin.cons (s⁻¹ • u) x) y)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0) (A : Fin k → Tensor) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      wide (reading Δ K (inv ∘ x) (inv ∘ y) (rotated x A) u u)
          (reading Δ K (inv ∘ x) (inv ∘ y) (rotated x A) u v) s t =
        jac Δ x y *
          same (reading Δ K x y A u (-u)) (reading Δ K x y A u v) s⁻¹ t := by
  have hm := UniqueCFT.tendsto_pos_mul_zero (inv_pos.mpr hs)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ),
    hm.eventually (pair_separated h ((neg_radius u).trans hu)),
    hm.eventually (pair_separated h hv)] with t ht he₁ he₂
  have h₁ := ht.1
  have h₂ := ht.2
  have h₃ : 0 < 1 - t^2 := by nlinarith
  obtain ⟨hl,hr,he⟩ := Cocycle.axis_end hs h₁ h₂ hu
  obtain ⟨hl',hr',he'⟩ := Cocycle.side_end hs h₁ hu hv hd
  have ha := hi.pair_eq he₁ hx hy A _ _ (mul_pos (inv_pos.mpr hs) h₁)
    (mul_pos (div_pos hs h₃) h₁) hl hr he
  have hb := hi.pair_eq he₂ hx hy A _ _ (mul_pos (inv_pos.mpr hs) h₁)
    (mul_pos (div_pos hs (show 0 < 1+t^2 by positivity)) h₁) hl' hr' he'
  simp only [Primary.wide, same, reading]
  rw [ha,hb,← mul_sub, mul_div_assoc]

theorem Inverts.wide_limit (hi : Inverts Δ K k) (hf : Fusion Δ K c)
    (hs : 0 < s) (hu : radius u = 1) (hv : radius v = 1) (hd : u ⬝ᵥ v = 0)
    (h : IsSeparated (Fin.cons (s⁻¹ • u) x) y)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0) (A : Fin k → Tensor) :
    Tendsto (Primary.wide (reading Δ K (inv ∘ x) (inv ∘ y) (rotated x A) u u)
          (reading Δ K (inv ∘ x) (inv ∘ y) (rotated x A) u v) s)
      (𝓝[>] 0) (𝓝 (jac Δ x y * ((s⁻¹)^3 *
        (c * head K x y A (s⁻¹ • u) (shear u v))))) := by
  have he : (-u) ⬝ᵥ v = 0 := by rw [neg_dotProduct,hd,neg_zero]
  have ht := hf.at_scale (inv_pos.mpr hs) h ((neg_radius u).trans hu) hv he A
  have hsh : shear (-u) v = shear u v := by
    unfold shear
    ext i j
    simp [vecMulVec_apply]
  rw [hsh] at ht
  exact (ht.const_mul (jac Δ x y)).congr' ((hi.wide hs hu hv hd h hx hy A).mono fun _ heq => heq.symm)

end StressTensor.Primary
end
