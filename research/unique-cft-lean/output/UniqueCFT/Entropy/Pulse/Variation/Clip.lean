module

public import UniqueCFT.Entropy.Pulse.Variation.Truncate
public import UniqueCFT.Entropy.Pulse.Ramp
import Mathlib.Tactic.Linarith

/-! Any two admissible shapes have common stationary shoulders.
Clipping only the exterior affine continuations gives a uniform
lower and upper bound for the two finite ramp constructions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Pulse.Layer Geometry.Pulse.Layer.Ramp PulseWord Set

variable {R h τ k : ℝ} {s : Speed R h τ k} {p q : Path}

private theorem clip_bound {f : ℝ → ℝ} (hf : Lip f) {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, ∀ x, |clip L f x| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := L)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  exact ⟨C,fun _ => hC _ ⟨le_max_left _ _,max_le hL.le (min_le_left _ _)⟩⟩

theorem exists_data (he : Path.endpoint p = Path.endpoint q) (i : Bool)
    (hL : 0 < offset R h τ k p i) (j m : Index s p q) :
    let L := offset R h τ k p i
    ∃ u t c M γ : ℝ, 0 < γ ∧ 0 < u - γ ∧ t + γ < L ∧
      Data L u t c M (clip L (j.val i)) ∧ Data L u t c M (clip L (m.val i)) ∧
      ∀ x, x ∉ Ioo u t → j.val i x = m.val i x := by
  let L := offset R h τ k p i
  have aux (a : Index s p q) : Lip (a.val i) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ x, x ≤ ε ∨ L - ε ≤ x → a.val i x = curve s p i x := by
    rcases a.property with ha|ha
    · exact ⟨ha.lip i,ha.near i⟩
    exact ⟨ha.lip i,near_of_endpoint ha he i⟩
  obtain ⟨hj,ε,hε,he₁⟩ := aux j
  obtain ⟨hm,η,hη,he₂⟩ := aux m
  let u := min (min ε η) (L/2)
  have hu : 0 < u := lt_min (lt_min hε hη) (half_pos hL)
  have hv : u ≤ L-u := by linarith only [show u ≤ L/2 from min_le_right _ _]
  obtain ⟨C,hC⟩ := clip_bound hj hL
  obtain ⟨D,hD⟩ := clip_bound hm hL
  let B := max 1 (max C D)
  have hb : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hb₁ : C ≤ B := le_max_of_le_right (le_max_left _ _)
  have hb₂ : D ≤ B := le_max_of_le_right (le_max_right _ _)
  have data {f : ℝ → ℝ} (hf : Lip f) (h : ∀ x, |clip L f x| ≤ B) :
      Data L u (L-u) (-B) (2*B) (clip L f) :=
    ⟨hu,hv,sub_lt_self _ hu,mul_pos two_pos hb,clip_lip _ hf,
      fun x => (abs_le.mp (h x)).1,fun x => by linarith only [(abs_le.mp (h x)).2]⟩
  refine ⟨u,L-u,-B,2*B,u/2,half_pos hu,by linarith only [hu],
    show L-u+u/2 < L from by linarith only [hu],
    data hj (fun x => (hC x).trans hb₁),data hm (fun x => (hD x).trans hb₂),?_⟩
  intro x hx
  have ht (t : ℝ) (ht : u ≤ t) : x ≤ t ∨ L-t ≤ x := by
    by_contra! hn
    exact hx ⟨ht.trans_lt hn.1,hn.2.trans_le (sub_le_sub_left ht _)⟩
  exact (he₁ x (ht ε (min_le_of_left_le (min_le_left _ _)))).trans
    (he₂ x (ht η (min_le_of_left_le (min_le_right _ _)))).symm

end UniqueCFT.Entropy.Pulse.Variation
end
