module

public import UniqueCFT.Geometry.Sector.Level.Basic
public import UniqueCFT.Geometry.Wedge.Apex
import Mathlib.Topology.Order.MonotoneConvergence

/-! Extension of a bounded-profile valuation by constant truncations.
The extension is used only to average finitely many types of diamonds.
The physical reading on other unbounded profiles is never identified
with this infimum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Transfer

open Filter Cone Set
open scoped Topology

def clip (F : ℝ → ℝ) (n : ℕ) (y : ℝ) := min (F y) ((n:ℝ)+1)

def below (Q : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {F | Continuous F ∧ (∃ c : ℝ, 0 < c ∧ ∀ y, c ≤ F y) ∧ F ≤ Q}

def extend (H : (ℝ → ℝ) → ℝ) (F : ℝ → ℝ) := ⨅ n, H (clip F n)

def Clipped (H : (ℝ → ℝ) → ℝ) (Q : ℝ → ℝ) : Prop :=
  Tendsto (fun n => H (clip Q n)) atTop (𝓝 (H Q))

variable {H : (ℝ → ℝ) → ℝ} {Q F G : ℝ → ℝ}

theorem clip_mem (hf : F ∈ below Q) (n : ℕ) : clip F n ∈ Level.bounded := by
  obtain ⟨c,hc,h⟩ := hf.2.1
  exact ⟨hf.1.min continuous_const,min c 1,(n:ℝ)+1,lt_min hc zero_lt_one,
    fun y => ⟨min_le_min (h y) (le_add_of_nonneg_left (by positivity)), min_le_right _ _⟩⟩

theorem clip_anti (h : ProfileValue Level.bounded H) (hf : F ∈ below Q) :
    Antitone (fun n => H (clip F n)) :=
  fun _ _ hnm => h.mono (clip_mem hf _) (clip_mem hf _)
    (fun _ => min_le_min le_rfl (add_le_add (Nat.cast_le.mpr hnm) le_rfl))

theorem below_sup (hf : F ∈ below Q) (hg : G ∈ below Q) : F ⊔ G ∈ below Q := by
  obtain ⟨c,hc,h⟩ := hf.2.1
  exact ⟨hf.1.max hg.1,⟨c,hc,fun y => (h y).trans (le_max_left _ _)⟩,
    sup_le hf.2.2 hg.2.2⟩

theorem below_inf (hf : F ∈ below Q) (hg : G ∈ below Q) : F ⊓ G ∈ below Q := by
  obtain ⟨c,hc,h⟩ := hf.2.1
  obtain ⟨d,hd,k⟩ := hg.2.1
  exact ⟨hf.1.min hg.1,⟨min c d,lt_min hc hd,fun y => min_le_min (h y) (k y)⟩,
    inf_le_of_left_le hf.2.2⟩

theorem tendsto_extend (h : ProfileValue Level.bounded H) (hq : Q ∈ below Q)
    (ht : Clipped H Q) (hf : F ∈ below Q) :
    Tendsto (fun n => H (clip F n)) atTop (𝓝 (extend H F)) := by
  refine tendsto_atTop_ciInf (clip_anti h hf) ⟨H Q,?_⟩
  rintro _ ⟨n,rfl⟩
  have hu : H Q ≤ H (clip Q n) := le_of_tendsto ht
    ((eventually_ge_atTop n).mono fun _ hj => clip_anti h hq hj)
  exact hu.trans (h.mono (clip_mem hf n) (clip_mem hq n)
    (fun y => min_le_min (hf.2.2 y) le_rfl))

theorem extension (h : ProfileValue Level.bounded H) (hq : Q ∈ below Q)
    (ht : Clipped H Q) : ProfileValue (below Q) (extend H) := by
  have lim := fun {F} (hf : F ∈ below Q) => tendsto_extend h hq ht hf
  refine ⟨?_,fun _ _ => below_sup,fun _ _ => below_inf,?_⟩
  · intro F hf G hg hfg
    exact le_of_tendsto_of_tendsto (lim hg) (lim hf) (Eventually.of_forall fun n =>
      h.mono (clip_mem hf n) (clip_mem hg n) (fun y => min_le_min (hfg y) le_rfl))
  · intro F G hf hg
    refine tendsto_nhds_unique ((lim hf).add (lim hg))
      (((lim (below_sup hf hg)).add (lim (below_inf hf hg))).congr ?_)
    intro n
    have hu : clip (F ⊔ G) n = clip F n ⊔ clip G n := by
      funext y
      exact min_max_distrib_right _ _ _
    have hd : clip (F ⊓ G) n = clip F n ⊓ clip G n := by
      funext y
      simp only [clip,Pi.inf_apply]
      simp only [min_assoc, min_comm, min_left_comm, min_self]
    rw [hu,hd]
    exact (h.split _ _ (clip_mem hf n) (clip_mem hg n)).symm

end UniqueCFT.Geometry.Sector.Transfer
end
