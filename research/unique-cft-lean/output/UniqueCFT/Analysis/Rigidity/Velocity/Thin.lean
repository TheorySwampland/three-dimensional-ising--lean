module

public import UniqueCFT.Analysis.Rigidity.Velocity.RefineShape
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Module

/-! Refinement with a transverse tolerance. The rate on a chord is a
single real number in a fixed interval. Rates are allowed to depend on
the chord, and the transverse error is independent of the rate bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def parallel (C ε : ℝ) (x y u v : E) : Prop :=
  link C x y u v ∧ ∃ k ∈ Icc (1:ℝ) C, ‖(v-u)-k • (y-x)‖ ≤ ε*‖y-x‖

def thin (S : Set E) (C ε : ℝ) : ℕ → (E → Set E) → E → Set E
  | 0, K, x => K x
  | k+1, K, x => {u ∈ thin S C ε k K x |
      ∀ y ∈ S, ∃ v ∈ thin S C ε k K y, parallel C ε x y u v}

variable {C ε a b : ℝ} {x y u v u' v' : E} {S : Set E} {K : E → Set E}

theorem parallel.mix (h : parallel C ε x y u v) (h' : parallel C ε x y u' v')
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
    parallel C ε x y (a • u+b • u') (a • v+b • v') := by
  obtain ⟨k,hk,hu⟩ := h.2
  obtain ⟨l,hl,hv⟩ := h'.2
  refine ⟨h.1.mix h'.1 ha hb he,a*k+b*l,convex_Icc _ _ hk hl ha hb he,?_⟩
  rw [show (a • v+b • v')-(a • u+b • u')-(a*k+b*l) • (y-x) =
    a • ((v-u)-k • (y-x))+b • ((v'-u')-l • (y-x)) by module]
  apply (norm_add_le _ _).trans
  rw [norm_smul_of_nonneg ha,norm_smul_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)).trans_eq
    (by rw [← add_mul,he,one_mul])

theorem parallel_closed (C ε : ℝ) (x y : E) :
    IsClosed {p : E × E | parallel C ε x y p.1 p.2} := by
  let T := {p : (E × E) × Icc (1:ℝ) C |
    ‖(p.1.2-p.1.1)-p.2.val • (y-x)‖ ≤ ε*‖y-x‖}
  have hT : IsClosed T := isClosed_le
    (((continuous_fst.snd.sub continuous_fst.fst).sub
      (continuous_snd.subtypeVal.smul continuous_const)).norm) continuous_const
  have he : {p : E × E | parallel C ε x y p.1 p.2} =
      {p : E × E | link C x y p.1 p.2} ∩ Prod.fst '' T := by
    ext p
    constructor
    · rintro ⟨h,k,hk,he⟩
      exact ⟨h,(p,⟨k,hk⟩),he,rfl⟩
    rintro ⟨h,⟨p,k⟩,he,rfl⟩
    exact ⟨h,k,k.property,he⟩
  rw [he]
  exact (link_closed C x y).inter (isClosedMap_fst_of_compactSpace T hT)

theorem thin_step (k : ℕ) : thin S C ε (k+1) K x ⊆ thin S C ε k K x := fun _ h => h.1

theorem thin_anti {j k : ℕ} (h : j ≤ k) : thin S C ε k K x ⊆ thin S C ε j K x := by
  induction k, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n _ ih => exact (thin_step n).trans ih

theorem thin_subset (k : ℕ) : thin S C ε k K x ⊆ K x :=
  thin_anti (Nat.zero_le k)

theorem thin_refine (k : ℕ) : thin S C ε k K x ⊆ refine S C k K x := by
  induction k generalizing x with
  | zero => exact Subset.rfl
  | succ k ih =>
    intro u hu
    refine ⟨ih hu.1,fun y hy => ?_⟩
    obtain ⟨v,hv,he⟩ := hu.2 y hy
    exact ⟨v,ih hv,he.1⟩

end UniqueCFT.Rigidity.Velocity
end
