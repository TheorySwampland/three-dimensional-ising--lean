module

public import UniqueCFT.Lattice.Report.Polymer.Built
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith

/-! The changed observation likelihood supplies one gate per coarse
cell. Its logarithm can be taken in a single holomorphic neighborhood
of the physical reference gain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

variable {H : Site → Type} [∀ i, Fintype (H i)] {a b : Site → A} {u v : HiddenState H}

variable {ι : Type} {U V : Finset ι}

namespace Gate

def single (i : Site) (g : A → H i → ℂ) (hc : 0 ≤ C) (hu : C ≤ 1)
    (hg : ∀ b y, ‖g b y‖ ≤ C) : Gate A H :=
  exponential {i} 8 (fun a x => g (a i) (x i)) C hc hu
    (fun _ _ _ _ ha hx => congrArg₂ g (ha _ (Finset.mem_singleton_self _))
      (hx _ (Finset.mem_singleton_self _)))
    (fun _ _ => hg _ _) (fun j hj => by
      obtain rfl := Finset.mem_singleton.mp hj
      exact Cover.small (Finset.singleton_subset_iff.mpr (mem_around.mpr (by
        rw [sub_self,ConstructiveQFT.Model.Ising3D.ScalingLimit.latticeRadius_eq_zero.mpr rfl]
        decide))))

def readings (I : Finset Site) (g : ∀ i, A → H i → ℂ) : Density A H :=
  fun a x => Complex.exp (∑ i ∈ I, g i (a i) (x i))

def factor := 343 * (κ^8 * 2)

theorem factor_pos : 0 < factor := by
  have := κ_pos
  unfold factor
  positivity

omit [∀ i, Fintype (H i)] in
theorem singles (I : Finset Site) (g : ∀ i, A → H i → ℂ) (hc : 0 ≤ C) (hu : C ≤ 1)
    (hg : ∀ i b y, ‖g i b y‖ ≤ C) :
    Built (readings I g) (factor*C) := by
  let G : ↥I → Gate A H := fun i => single i.val (g i.val) hc hu (hg i.val)
  have he (i : ↥I) (a : Site → A) (x : HiddenState H) :
      (G i).value a x + 1 = Complex.exp (g i.val (a i.val) (x i.val)) := sub_add_cancel _ _
  refine ⟨↥I,inferInstance,G,fun i _ a x => by rw [he]; exact Complex.exp_ne_zero _,?_,?_⟩
  · intro i
    let h : Site → ℝ := fun j => if j ∈ around i 3 then κ^8 * (2*C) else 0
    have hb (j : ↥I) : (G j).expense i ≤ h j.val := by
      rw [expense]
      by_cases hj : j.val ∈ around i 3
      · have hv : ¬Disjoint (G j).sites (around i 3) :=
          Finset.not_disjoint_iff.mpr ⟨_,Finset.mem_singleton_self _,hj⟩
        rw [ite_eq_left hv]
        rw [show h j.val = _ from ite_eq_left hj]
        exact cost_bound (G j)
      · have hv : Disjoint (G j).sites (around i 3) :=
          Finset.disjoint_singleton_left.mpr hj
        rw [ite_eq_right (not_not.mpr hv)]
        simp [h,hj]
    refine (Finset.sum_le_sum (fun j _ => hb j)).trans ?_
    rw [Finset.sum_coe_sort I h]
    unfold h
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have hh : ((I.filter (fun j => j ∈ around i 3)).card : ℝ) ≤ 343 := by
      exact_mod_cast (Finset.card_le_card (show I.filter (fun j => j ∈ around i 3) ⊆
        around i 3 from fun _ hj => (Finset.mem_filter.mp hj).2)).trans (around_card i)
    refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ κ^8 * (2*C))).trans_eq ?_
    unfold factor
    ring
  · funext a x
    rw [readings,active]
    simp only [he,Complex.exp_sum]
    exact (Finset.prod_coe_sort I (fun j => Complex.exp (g j (a j) (x j)))).symm

end Gate

end UniqueCFT.Report.Polymer
end
