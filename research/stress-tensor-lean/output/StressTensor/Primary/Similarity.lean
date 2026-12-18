module

public import StressTensor.Primary.Span
public import UniqueCFT.Analysis.Multiplicative

/-! Similarities commute with extraction of a stress from a normalized
magnetic pair. This gives degree three independently at every stress slot. -/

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

theorem separated_magnetic_pair {a b : Point 2}
    (ha : IsSeparated (Fin.cons a x) y) (hb : IsSeparated (Fin.cons b x) y) (hab : a ≠ b) :
    IsSeparated x (Fin.cons a (Fin.cons b y)) := by
  obtain ⟨h, hx, hy⟩ := head_separated_iff.mp ha
  obtain ⟨_, hx', hy'⟩ := head_separated_iff.mp hb
  obtain ⟨hi,hj,hij⟩ := separated_iff.mp h
  rw [separated_iff, Fin.cons_injective_iff, Fin.cons_injective_iff]
  refine ⟨hi, ⟨?_, ?_, hj⟩, ?_⟩
  · rintro ⟨j,he⟩
    cases j using Fin.cases with
    | zero => exact hab he.symm
    | succ j => exact hy j he
  · rintro ⟨j,he⟩
    exact hy' j he
  · intro i j
    cases j using Fin.cases with
    | zero => exact hx i
    | succ j =>
      cases j using Fin.cases with
      | zero => exact hx' i
      | succ j => exact hij i j

theorem ends_distinct (he : radius e = 1) (p : Point 2) (hr : 0 < r) : p+r • e ≠ p-r • e := by
  have hn : e ≠ 0 := by
    rintro rfl
    norm_num [radius] at he
  intro h
  rw [sub_eq_add_neg] at h
  have h₁ := add_left_cancel h
  have h₂ : (2 : ℝ) • (r • e) = 0 := by
    rw [two_smul]
    exact (congrArg (r • e + ·) h₁).trans (add_neg_cancel _)
  exact smul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (smul_ne_zero hr.ne' hn) h₂

theorem pair_separated (h : IsSeparated (Fin.cons p x) y) (he : radius e = 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), IsSeparated x (Fin.cons (p+t • e) (Fin.cons (p-t • e) y)) := by
  have ht : Tendsto (fun t : ℝ => t • e) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).smul_const e)
  have hp := (tendsto_const_nhds (x := p)).add ht
  have hm := (tendsto_const_nhds (x := p)).sub ht
  rw [add_zero] at hp
  rw [sub_zero] at hm
  filter_upwards [self_mem_nhdsWithin, hp.eventually (head_eventually h),
    hm.eventually (head_eventually h)] with t hpos ht₁ ht₂
  exact separated_magnetic_pair ht₁ ht₂ (ends_distinct he p hpos)

theorem Similar.pair_eq (hS : Similar Δ K k) (h : IsSeparated (Fin.cons p x) y)
    (A : Fin k → Tensor) (he : radius e = 1) (hQ : Q.transpose * Q = 1) (v : Point 2)
    (hr : 0 < r) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      pair Δ K (move Q v r ∘ x) (move Q v r ∘ y) (transform Q ∘ A) (move Q v r p)
        (Q.mulVec e) (r*t) = factor Δ k m r * pair Δ K x y A p e t := by
  filter_upwards [self_mem_nhdsWithin, pair_separated h he] with t hpos ht
  have hp := hS _ _ ht A Q v r hQ hr
  have h₁ : move Q v r (p + t • e) = move Q v r p + (r*t) • Q.mulVec e := by
    rw [move, move, mulVec_add, mulVec_smul, smul_add, smul_smul, add_right_comm]
  have h₂ : move Q v r (p - t • e) = move Q v r p - (r*t) • Q.mulVec e := by
    rw [move, move, mulVec_sub, mulVec_smul, smul_sub, smul_smul, sub_add_eq_add_sub]
  rw [Fin.comp_cons, Fin.comp_cons, h₁, h₂, factor_pair _ _ _ hr] at hp
  unfold pair
  rw [hp, hS _ _ (head_separated_iff.mp h).1 A Q v r hQ hr,
    show 2 * (r*t) = r * (2*t) by ring, Real.mul_rpow hr.le (mul_nonneg zero_le_two
      (le_of_lt (show 0 < t from hpos)))]
  have hn := (Real.rpow_pos_of_pos hr (2*Δ)).ne'
  field_simp

theorem Similar.shear_eq (hS : Similar Δ K k) (hf : Fusion Δ K c) (hc : c ≠ 0)
    (h : IsSeparated (Fin.cons p x) y) (A : Fin k → Tensor)
    (hQ : Q.transpose * Q = 1) (v : Point 2) (hr : 0 < r)
    (he : radius e = 1) (hu : radius f = 1) (hef : e ⬝ᵥ f = 0) :
    head K (move Q v r ∘ x) (move Q v r ∘ y) (transform Q ∘ A) (move Q v r p)
      (transform Q (shear e f)) = factor Δ (k+1) m r * head K x y A p (shear e f) := by
  have h' := head_map h (move_injective hQ v hr)
  have hin := hf x y p h A e f he hu hef
  have hout := (hf _ _ _ h' (transform Q ∘ A) _ _ ((radius_mulVec hQ e).trans he)
    ((radius_mulVec hQ f).trans hu) ((dot_rotate hQ e f).trans hef)).comp
    (UniqueCFT.tendsto_pos_mul_zero hr)
  rw [transform_shear, factor_succ _ _ _ hr]
  apply mul_left_cancel₀ hc
  rw [mul_left_comm c]
  refine tendsto_nhds_unique hout ((hin.const_mul (factor Δ k m r / r^3)).congr' ?_)
  filter_upwards [hS.pair_eq h A he hQ v hr, hS.pair_eq h A hu hQ v hr] with t h₁ h₂
  simp only [Function.comp_apply, Function.comp_def] at h₁ h₂ ⊢
  rw [h₁, h₂, mul_pow]
  ring

theorem Similar.step (hS : Similar Δ K k) (hf : Fusion Δ K c) (hc : c ≠ 0)
    (hs : IsSymmetricTraceless K) : Similar Δ K (k+1) := by
  intro m x y h A Q v r hQ hr
  obtain ⟨p,x,rfl⟩ := Fin.exists_cons x
  obtain ⟨B,A,rfl⟩ := Fin.exists_cons A
  rw [Fin.comp_cons, Fin.comp_cons]
  exact head_of_shear hs h (head_map h (move_injective hQ v hr)) hQ
    (fun _ _ he hu hef => hS.shear_eq hf hc h A hQ v hr he hu hef) B

theorem similar (hm : IsConformallyCovariant Δ (magneticKernel K)) (hf : Fusion Δ K c)
    (hc : c ≠ 0) (hs : IsSymmetricTraceless K) (k : ℕ) : Similar Δ K k := by
  induction k with
  | zero => exact (zero_covariance hm).1
  | succ k ih => exact ih.step hf hc hs

end StressTensor.Primary
end
