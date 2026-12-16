module

public import UniqueCFT.Entropy.WordClipRange
public import UniqueCFT.Entropy.WordVector
import Mathlib.Tactic.Linarith

/-!
# Bounded orbit approximation by a generating star algebra

Use two-vector strong-star approximation before applying the bounded
transform. Returning from the norm closure to the algebra costs a fixed
factor in the bound and an arbitrarily small error on the given vector.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Double

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {D : StarSubalgebra ℂ (H →L[ℂ] H)}
    {a : H →L[ℂ] H} {Ω : H}

theorem clip_orbit_closure
    (ha : a ∈ (D : Set (H →L[ℂ] H)).centralizer.centralizer) (hΩ : ‖Ω‖ = 1) :
    clip a Ω ∈ closure {x | ∃ b ∈ D, ‖b‖ ≤ 2 ∧ b Ω = x} := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let v (i : Bool) := if i then base a Ω else clip a Ω
  obtain ⟨b,hb,hn⟩ := Amplification.exists_close ha v (show (0:ℝ) < ε/4 by positivity)
  have h₁ : dist (a (base a Ω)) (b (base a Ω)) < ε/4 := (hn true).1
  have h₂ : dist (star a (clip a Ω)) (star b (clip a Ω)) < ε/4 := (hn false).2
  have h₃ : dist (clip a Ω) (clip b Ω) < ε/2 := by
    rw [dist_comm]
    apply (clip_dist a b Ω).trans_lt
    rw [dist_comm (b _)]
    linarith only [h₁,h₂]
  have hc : clip b ∈ closure (D : Set (H →L[ℂ] H)) := clip_closure hb
  obtain ⟨c,hc,hbc⟩ := Metric.mem_closure_iff.mp hc _ (lt_min one_pos (half_pos hε))
  have hn : ‖c‖ ≤ 2 := by
    have h := norm_sub_norm_le c (clip b)
    rw [dist_comm, dist_eq_norm] at hbc
    linarith only [h, clip_norm b, (lt_min_iff.mp hbc).1]
  have h₄ : dist (clip b Ω) (c Ω) < ε/2 := by
    rw [dist_eq_norm, ← sub_apply]
    apply ((clip b - c).le_opNorm Ω).trans_lt
    rw [hΩ, mul_one, ← dist_eq_norm]
    exact (lt_min_iff.mp hbc).2
  exact ⟨c Ω, ⟨c, hc, hn, rfl⟩, (dist_triangle _ _ _).trans_lt (by linarith only [h₃,h₄])⟩

theorem bounded_orbit (hΩ : ‖Ω‖ = 1)
    (hg : ∀ b ∈ M, b ∈ (D : Set (H →L[ℂ] H)).centralizer.centralizer) (ha : a ∈ M) :
    ∃ b : ℕ → H →L[ℂ] H, (∀ n, b n ∈ D) ∧ (∀ n, ‖b n‖ ≤ 4*‖a‖+1) ∧
      Tendsto (fun n => b n Ω) atTop (𝓝 (a Ω)) := by
  let k := ‖a‖ + 1/4
  have hk : 0 < k := by unfold k; positivity
  have hm : k⁻¹ • a ∈ M := Uniform.smul_mem_real ha _
  have hn : ‖k⁻¹ • a‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk.le)]
    exact (inv_mul_le_iff₀ hk).mpr (by rw [mul_one]; unfold k; linarith)
  obtain ⟨x,hx,he⟩ := twice_clip hm hn
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp (clip_orbit_closure (hg x hx) hΩ)
  choose c hc hb hc' using hz
  refine ⟨fun n => k • (c n+c n), ?_, ?_, ?_⟩
  · intro n
    change k • (c n + c n) ∈ D
    rw [← Complex.coe_smul]
    exact D.smul_mem (add_mem (hc n) (hc n)) _
  · intro n
    rw [norm_smul, Real.norm_of_nonneg hk.le]
    have hl := mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add (hb n) (hb n))) hk.le
    exact hl.trans_eq (by unfold k; ring)
  · have hv : k • (clip x Ω+clip x Ω) = a Ω := by
      rw [← add_apply, he, smul_apply, smul_inv_smul₀ hk.ne']
    rw [← hv]
    simp only [smul_apply, add_apply, hc']
    exact (ht.add ht).const_smul k

end UniqueCFT.Entropy.PulseWord.Algebra.Double
end
