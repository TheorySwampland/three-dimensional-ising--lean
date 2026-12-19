module

public import StressTensor.IsingIII.Deformation.Cone.Limit
import StressTensor.IsingIII.Deformation.Jacobian

/-! Two distinct directional stretch factors cannot both be canceled by
the same positive scalar amplitude. A surviving direction yields a
uniformly signed response on a cone of short segments. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation.Change

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {F : Change} {p e : Point 2} {Δ : ℝ}

/-- A single unit direction with nontrivial limiting ratio suffices,
even when the tangent map preserves angles. -/
theorem exists_cone_of_direction (he : radius e = 1)
    (hne : F.a p * F.a p * radius (fderiv ℝ F.φ p e) ^ (-2 * Δ) ≠ 1) :
    ∃ (δ d c : ℝ), 0 < δ ∧ (d = 1 ∨ d = -1) ∧ 0 < c ∧
      ∀ y u : Point 2, dist y p < δ → dist u e < δ → ∀ s : ℝ, 0 < s → s < δ →
        c ≤ d * (F.ratio Δ (y + s • u) y - 1) := by
  let L := 𝓝[{z : Point 2 × Point 2 × ℝ | 0 < z.2.2}] (p,e,0)
  have hy : Tendsto (fun z => z.1) L (𝓝 p) :=
    continuousAt_fst.continuousWithinAt
  have hu : Tendsto (fun z => z.2.1) L (𝓝 e) :=
    continuous_snd.fst.continuousAt.continuousWithinAt
  have hs : Tendsto (fun z => z.2.2) L (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨continuous_snd.snd.continuousAt.continuousWithinAt, self_mem_nhdsWithin⟩
  let b := F.a p * F.a p * radius (fderiv ℝ F.φ p e) ^ (-2 * Δ) - 1
  have hb : b ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨d,hd,hpos⟩ : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ 0 < d * b := by
    rcases hb.lt_or_gt with h | h
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul]; exact neg_pos.mpr h⟩
    · exact ⟨1, Or.inl rfl, by rwa [one_mul]⟩
  have ht := ((tendsto_ratio Δ he (F.deriv_ne p he) hy hu hs).sub_const 1).const_mul d
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (ht.eventually_const_lt (half_lt_self hpos)))
  refine ⟨δ,d,_,hδ,hd,half_pos hpos,?_⟩
  intro y u hy' hu' s hs' hsδ
  refine (hnear (y := (y,u,s)) ?_ hs').le
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hs']
  exact max_lt hy' (max_lt hu' hsδ)

/-- A scalar amplitude cannot cancel two unequal directional powers. -/
theorem exists_cone (hd : 0 < Δ) (han : F.Anisotropic p) :
    ∃ (e : Point 2) (δ d c : ℝ), radius e = 1 ∧ 0 < δ ∧ (d = 1 ∨ d = -1) ∧ 0 < c ∧
      ∀ y u : Point 2, dist y p < δ → dist u e < δ → ∀ s : ℝ, 0 < s → s < δ →
        c ≤ d * (F.ratio Δ (y + s • u) y - 1) := by
  obtain ⟨e,f,he,hf,hne⟩ := han
  have hex : ∃ u : Point 2, radius u = 1 ∧
      F.a p * F.a p * radius (fderiv ℝ F.φ p u) ^ (-2 * Δ) ≠ 1 := by
    by_cases h : F.a p * F.a p * radius (fderiv ℝ F.φ p e) ^ (-2 * Δ) = 1
    · refine ⟨f,hf,fun h' => hne ?_⟩
      have ha := mul_ne_zero (F.positive p).ne' (F.positive p).ne'
      exact (Real.rpow_left_inj (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hd.ne')).mp
          (mul_left_cancel₀ ha (h.trans h'.symm))
    exact ⟨e,he,h⟩
  obtain ⟨u,hu,hgap⟩ := hex
  obtain ⟨δ,d,c,hδ,hs,hc,hcone⟩ := exists_cone_of_direction hu hgap
  exact ⟨u,δ,d,c,hu,hδ,hs,hc,hcone⟩

end StressTensor.IsingIII.Deformation.Change
end
