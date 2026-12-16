module

public import UniqueCFT.Analysis.Rigidity.Profile.Configuration
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith

/-! Minimal pairwise separation is homogeneous and two-Lipschitz
in the coordinate maximum norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {x : Config ι} {r : ℝ}

def pairs (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι × ι) :=
  Finset.univ.filter fun p => p.1 ≠ p.2

theorem pair_exists (ι : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    (pairs ι).Nonempty := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  exact ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩⟩

def least (x : Config ι) :=
  (pairs ι).inf' (pair_exists ι) (fun p => dist (place x p.1) (place x p.2))

theorem le_least_iff : r ≤ least x ↔ ∀ i j, i ≠ j → r ≤ dist (place x i) (place x j) := by
  rw [least,Finset.le_inf'_iff]
  exact ⟨fun h i j hij => h (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩),
    fun h _ hp => h _ _ (Finset.mem_filter.mp hp).2⟩

theorem least_eq (x : Config ι) :
    ∃ i j, i ≠ j ∧ least x = dist (place x i) (place x j) := by
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_inf' (pair_exists ι)
    (fun p => dist (place x p.1) (place x p.2))
  exact ⟨p.1,p.2,(Finset.mem_filter.mp hp).2,he⟩

def separation (ι : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι] : Gap (ι × Fin 3) where
  val := least
  continuous := Continuous.finset_inf'_apply
    (f := fun p : ι × ι => fun x : Config ι => dist (place x p.1) (place x p.2))
    (pair_exists ι) (fun p _ => (continuous_place _).dist (continuous_place _))
  scale t ht x := by
    have hd (i j : ι) : dist (place (t • x) i) (place (t • x) j) =
        t * dist (place x i) (place x j) := by
      change dist (t • place x i) (t • place x j) = _
      rw [dist_eq_norm,←smul_sub,norm_smul_of_nonneg ht.le,←dist_eq_norm]
    refine le_antisymm ?_ (le_least_iff.mpr fun i j hij => ?_)
    · obtain ⟨i,j,hij,he⟩ := least_eq x
      rw [he,←hd]
      exact le_least_iff.mp le_rfl i j hij
    rw [hd]
    exact mul_le_mul_of_nonneg_left (le_least_iff.mp le_rfl i j hij) ht.le

theorem le_separation_iff :
    r ≤ (separation ι).val x ↔ ∀ i j, i ≠ j → r ≤ dist (place x i) (place x j) :=
  le_least_iff

theorem separation_stable (ι : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    Stable (separation ι) 2 := by
  refine ⟨zero_le_two,fun x y => ?_⟩
  obtain ⟨i,j,hij,he⟩ := least_eq y
  have h₁ := (le_separation_iff (x := x)).mp le_rfl i j hij
  have h₂ := dist_dist_dist_le (place x i) (place x j) (place y i) (place y j)
  rw [Real.dist_eq] at h₂
  change (separation ι).val x ≤ least y + _
  linarith only [h₁,he,(abs_le.mp h₂).2,place_dist_le x y i,place_dist_le x y j]

theorem separation_extend_iff {z : Vector} :
    r ≤ (separation (Option ι)).val (extend x z) ↔
      r ≤ (separation ι).val x ∧ ∀ i, r ≤ dist z (place x i) := by
  rw [le_separation_iff,le_separation_iff]
  refine ⟨fun h => ⟨fun i j hij => h (some i) (some j) (by simpa),fun i =>
    h none (some i) (by simp)⟩,?_⟩
  rintro ⟨ha,hb⟩ (_|i) (_|j) hij
  · exact (hij rfl).elim
  · exact hb j
  · rw [dist_comm]
    exact hb i
  exact ha i j (fun h => hij (congrArg some h))

end UniqueCFT.Rigidity.Profile
end
