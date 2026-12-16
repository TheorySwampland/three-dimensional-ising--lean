module

public import UniqueCFT.Analysis.Rigidity.Ward.LocalExpansion
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! The two terms associated to a collision with one external
mark. The cutoff increment and the directional boundary defect
are both removable after subtracting the appropriate energy-three
coefficient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Filter Set
open Profile (Config place extend Cutoff)
open scoped Topology

variable {X ι E V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {χ : Position → ℝ} {r R : ℝ}

theorem Removable.eventuallyEq {T : Set X} {u v : X → ℕ → V} (hu : Removable T r u)
    (hr : 0 ≤ r) (he : ∀ᶠ n : ℕ in atTop, ∀ x ∈ T, u x n = v x n) : Removable T r v := by
  have hz : Small T r (v-u) := by
    refine ⟨0,le_rfl,?_⟩
    filter_upwards [he] with n hn x hx
    simp [hn x hx]
  simpa only [sub_add_cancel] using hz.removable.add hu hr

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E} {K : Kernel (Option ι) E V} {G : Kernel ι E V} {J : ℝ → E →L[ℝ] E}
    {D S : E →L[ℝ] E} {Y : Velocity} {v : ι → E} {i : ι} {T : Set (Config ι)}

def nearby (K : Kernel (Option ι) E V) (w : E) (v : ι → E) (i : ι)
    (x : Config ι) (z : Position) :=
  K (extend x (place x i + z)) (extendSlots v w)

variable [DecidableEq ι]

def jump (χ : Position → ℝ) (r : ℝ) (J : ℝ → E →L[ℝ] E)
    (G : Kernel ι E V) (K : Kernel (Option ι) E V) (w : E) (v : ι → E)
    (i : ι) (x : Config ι) (n : ℕ) : V :=
  shell (fun z => χ (r⁻¹ • z) - χ z) r (nearby K w v i) x n -
    (G x (slot (J (logRadius r (n+1))) v i) - G x (slot (J (logRadius r n)) v i))

def boundary (Y : Velocity) (χ : Position → ℝ) (r : ℝ) (D S : E →L[ℝ] E)
    (G : Kernel ι E V) (K : Kernel (Option ι) E V) (w : E) (v : ι → E)
    (i : ι) (x : Config ι) (n : ℕ) : V :=
  Y.scale (place x i) • G x (slot (twist D D S (logRadius r n)) v i) +
    annulusFlux Y χ (r^n) K w x v i

structure Contact (T : Set (Config ι)) (χ : Position → ℝ) (r : ℝ)
    (D S : E →L[ℝ] E) (J : ℝ → E →L[ℝ] E)
    (G : Kernel ι E V) (K : Kernel (Option ι) E V) (w : E) (v : ι → E) (i : ι) : Prop where
  value : Removable T r (jump χ r J G K w v i)
  flux : ∀ Y, Removable T r (boundary Y χ r D S G K w v i)

variable {α : Type*} [Fintype α] {W : α → Type*}
    [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)]
    {Z : ∀ j, Position → W j} {a : α} {L : ∀ j, Config ι → W j →L[ℝ] V}

omit [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem LocalExpansion.ring (h : LocalExpansion T (nearby K w v i) L Z)
    (hr : r ∈ Ioo 0 1) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ T,
      ContinuousOn (fun z => nearby K w v i x (r^n • z)) {z | ‖z‖ ∈ Icc 1 R} := by
  obtain ⟨ε,_,he,_,hb⟩ := h.local_bound
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).mul_const R
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn x hx
  refine (hb x hx).1.comp
    (show Continuous (fun z : Position => r^n • z) by fun_prop).continuousOn ?_
  intro z hz
  have hp := pow_pos hr.1 n
  change 0 < ‖r^n • z‖ ∧ ‖r^n • z‖ < ε
  rw [norm_smul_of_nonneg hp.le]
  exact ⟨mul_pos hp (zero_lt_one.trans_le hz.1),
    (mul_le_mul_of_nonneg_left hz.2 hp.le).trans_lt hn⟩

variable [∀ j, CompleteSpace (W j)] [CompleteSpace V]

theorem LocalExpansion.jump (h : LocalExpansion T (nearby K w v i) L Z) (c : Channels a Z)
    (hχ : Cutoff χ R) (he : ∀ x ∈ T, Traces χ J G x v i (part L Z a x)) :
    Removable T c.r (Ward.jump χ c.r J G K w v i) := by
  refine (h.principal c (ShellTest.step hχ c.ratio.1)).congr c.ratio.1.le fun x hx => ?_
  ext n
  rw [Pi.sub_apply,Pi.sub_apply,show shell (fun z => χ (c.r⁻¹ • z) - χ z) c.r (part L Z a) x n =
    _ from (he x hx).step hχ ((L a x).continuous.comp_continuousOn (h.continuous a)) c.ratio.1 n]
  rfl

end UniqueCFT.Rigidity.Ward
end
