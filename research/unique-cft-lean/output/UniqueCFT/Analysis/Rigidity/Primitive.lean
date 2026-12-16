module

public import UniqueCFT.Analysis.Rigidity.Work
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common cluster limit of the bounded polygonal integrals supplies
a real potential. The endpoint inequality is uniform over all short
chords. This construction also applies when the cone is merely Lipschitz. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {v H : E → ℝ} {ω : Form E} {K : ℝ}

structure Primitive (S : Set E) (v : E → ℝ) (ω : Form E) (H : E → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  vanishes : ∀ x ∈ S, v x = 0 → H x = 0
  close : ∀ ε : ℝ, 0 < ε → ∃ δ > (0:ℝ), ∀ x ∈ S, ∀ y ∈ S, ‖y-x‖ ≤ δ →
    |H y-H x-edge ω x y| ≤ C*(‖x‖+‖y‖)*(v x+v y+ε)*‖y-x‖

private theorem bounded_limit (u : Ultrafilter ℕ) (p : ℕ → ℝ) (C : ℝ)
    (hb : ∀ᶠ i in (u : Filter ℕ), |p i| ≤ C) :
    ∃ z : ℝ, Tendsto p u (𝓝 z) := by
  have h : (u.map p : Filter ℝ) ≤ 𝓟 (Icc (-C) C) := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact hb.mono fun _ hi => abs_le.mp hi
  obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds _ h
  rw [Ultrafilter.coe_map] at hz
  exact ⟨z,hz⟩

theorem ControlledCone.primitive (q : ControlledCone S v)
    (hK : 0 ≤ K) (hv : ∀ x ∈ S, 0 ≤ v x) (hb : ∀ x ∈ S, ‖ω x‖ ≤ K * v x)
    (hc : Circulation S v ω K) :
    ∃ (H : E → ℝ) (C : ℝ), Primitive S v ω H C := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hn : ∀ᶠ n in (u : Filter ℕ), 0 < n := (eventually_gt_atTop 0).filter_mono hu
  have hp (x : E) : ∃ z : ℝ, x ∈ S → Tendsto (fun n => q.price ω n x) u (𝓝 z) := by
    by_cases hx : x ∈ S
    · obtain ⟨z,hz⟩ := bounded_limit u (fun n => q.price ω n x) _
        (hn.mono fun _ h => q.bound hK hb hx (hv x hx) h)
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose H hH using hp
  have hq := q.pos
  refine ⟨H,2*(K*q.C+1)*q.C*q.C,by positivity,?_,?_⟩
  · intro x hx he
    have h := le_of_tendsto (hH x hx).abs (hn.mono fun _ h => q.bound hK hb hx (hv x hx) h)
    rw [he,mul_zero,mul_zero,zero_mul] at h
    exact abs_nonpos_iff.mp h
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := q.compare hK hv hc hε
  refine ⟨δ,hδ,fun x hx y hy hxy => ?_⟩
  have hlim := (((hH y hy).sub (hH x hx)).sub_const (edge ω x y)).abs
  refine (le_of_tendsto hlim ((hd x hx y hy hxy).filter_mono hu)).trans ?_
  have he : K*(q.C*(v x+v y))+ε ≤ (K*q.C+1)*(v x+v y+ε) := by
    linarith only [hv x hx,hv y hy,mul_nonneg (mul_nonneg hK hq.le) hε.le]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he zero_le_two) (by positivity : 0 ≤ q.C * ‖y-x‖))
    (by positivity : 0 ≤ q.C * (‖x‖+‖y‖))).trans_eq ?_
  ring

end UniqueCFT.Rigidity
end
