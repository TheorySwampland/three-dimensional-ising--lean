module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectTower
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common limit of all finite towers. The endpoint field is
obtained along the same ultrafilter as every fixed level. Its
tail estimate and all the halfspace constraints survive the limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Filter Metric
open scoped Classical Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {N n i : ℕ} {q R δ : ℝ} {U : ℕ → E → E} {x : E}

theorem Tower.tail (h : Tower S N q R δ U n) (hq : 0 < q) (hq' : q < 1)
    (hR : 0 < R) (hδ : 0 ≤ δ) (hi : i ≤ n) (hx : x ∈ S) :
    ‖U n x-U i x‖ ≤ (2*δ/(1-q))*(q^i*R) := by
  let A (k : ℕ) := (2*δ/(1-q))*(q^k*R)
  have hs := sub_pos.mpr hq'
  have he (k : ℕ) : 2*(δ*(q^k*R)) = A k - A (k+1) := by
    unfold A
    rw [pow_succ]
    field_simp
  have ht (k : ℕ) (hk : i ≤ k) (hn : k ≤ n) : ‖U k x-U i x‖ ≤ A i - A k := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      refine (norm_sub_le_norm_sub_add_norm_sub _ (U k x) _).trans ?_
      have hm := h.move k hn x hx
      rw [he] at hm
      exact (add_le_add hm (ih (Nat.le_of_lt hn))).trans_eq (by ring)
  exact (ht n hi le_rfl).trans (sub_le_self _ (by unfold A; positivity))

theorem Tower.bounded (h : Tower S N q R δ U n) (hq : 0 < q) (hq' : q < 1)
    (hR : 0 < R) (hδ : 0 ≤ δ) (hi : i ≤ n) (hx : x ∈ S) :
    ‖U i x‖ ≤ (2*δ/(1-q))*R + ‖(-Real.log R) • x‖ := by
  have h' : Tower S N q R δ U i := ⟨h.start,
    fun k hk => h.move k (hk.trans_le hi),fun k hk => h.incr k (hk.trans hi)⟩
  have ht := h'.tail hq hq' hR hδ (Nat.zero_le _) hx
  rw [pow_zero,one_mul] at ht
  rw [← h.start x hx]
  exact (norm_le_norm_sub_add (U i x) (U 0 x)).trans (add_le_add_left ht _)

variable [FiniteDimensional ℝ E] {H : E → Set (E × ℝ)}

private theorem tower_cluster (f : Ultrafilter ℕ) {v : ℕ → E} {B : ℝ}
    (h : ∀ᶠ n in f, ‖v n‖ ≤ B) :
    Tendsto v f (𝓝 (limUnder (f : Filter ℕ) v)) := by
  have hm : ∀ᶠ n in f, v n ∈ closedBall (0:E) B :=
    h.mono fun _ hn => mem_closedBall_zero_iff.mpr hn
  obtain ⟨x,_,hx : Tendsto v f (𝓝 _)⟩ :=
    (isCompact_closedBall (0:E) B).ultrafilter_le_nhds (f.map v) (le_principal_iff.mpr hm)
  exact tendsto_nhds_limUnder ⟨x,hx⟩

theorem tower_limit (hq : 0 < q) (hq' : q < 1) (hR : 0 < R) (hδ : 0 ≤ δ)
    (h : ∀ n : ℕ, ∃ U : ℕ → E → E, Tower S N q R δ U n ∧
      ∀ x ∈ S, ∀ a ∈ H x, 0 ≤ ⟪a.1,U n x⟫ + a.2 + δ*(q^n*R)*‖a.1‖) :
    ∃ U : ℕ → E → E, (∀ n, Tower S N q R δ U n) ∧
      ∃ V : E → E, (∀ x ∈ S, ∀ a ∈ H x, 0 ≤ ⟪a.1,V x⟫ + a.2) ∧
      ∀ x ∈ S, ∀ i : ℕ, ‖V x-U i x‖ ≤ (2*δ/(1-q))*(q^i*R) := by
  choose W hW hH using h
  let f := Ultrafilter.of (atTop : Filter ℕ)
  have hf : (f : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let U (i : ℕ) (x : E) := limUnder (f : Filter ℕ) (fun n => W n i x)
  let V (x : E) := limUnder (f : Filter ℕ) (fun n => W n n x)
  have ht (i : ℕ) (x : E) (hx : x ∈ S) : Tendsto (fun n => W n i x) f (𝓝 (U i x)) :=
    tower_cluster f (((eventually_ge_atTop i).mono
      (fun n hn => (hW n).bounded hq hq' hR hδ hn hx)).filter_mono hf)
  have hv (x : E) (hx : x ∈ S) : Tendsto (fun n => W n n x) f (𝓝 (V x)) :=
    tower_cluster f (Eventually.of_forall fun n => (hW n).bounded hq hq' hR hδ le_rfl hx)
  refine ⟨U,fun n => ⟨fun x hx => ?_,fun i _ x hx => ?_,fun i _ x hx y hy => ?_⟩,
    V,fun x hx a ha => ?_,fun x hx i => ?_⟩
  · exact tendsto_nhds_unique (ht 0 x hx) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => ((hW n).start x hx).symm))
  · exact le_of_tendsto (((ht (i+1) x hx).sub (ht i x hx)).norm)
      (((eventually_gt_atTop i).mono fun m hm => (hW m).move i hm x hx).filter_mono hf)
  · unfold Increment
    exact le_of_tendsto ((((ht i y hy).sub (ht i x hx)).sub_const
      (slopeAt q R i • (y-x))).norm) (((eventually_ge_atTop i).mono
        fun m hm => (hW m).incr i hm x hx y hy).filter_mono hf)
  · have hq₀ := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').mono_left hf
    have hp := ((((innerSL ℝ a.1).continuous.tendsto _).comp (hv x hx)).add_const a.2).add
      (((hq₀.mul_const R).const_mul δ).mul_const ‖a.1‖)
    have hl := ge_of_tendsto hp (Eventually.of_forall fun n => hH n x hx a ha)
    change 0 ≤ ⟪a.1,V x⟫ + a.2 + δ*(0*R)*‖a.1‖ at hl
    simpa only [zero_mul,mul_zero,add_zero] using hl
  exact le_of_tendsto (((hv x hx).sub (ht i x hx)).norm) (((eventually_ge_atTop i).mono
    fun n hn => (hW n).tail hq hq' hR hδ hn hx).filter_mono hf)

end UniqueCFT.Rigidity.Velocity.Pass
end
