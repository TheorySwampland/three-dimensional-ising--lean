module

public import UniqueCFT.Lattice.Report.Polymer.Posterior

/-! A conditional identity established on a cavity remains exact after
summing additional sites and after multiplying by exterior factors.
No division by a perturbed partition is needed in that identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

variable {H : Site → Type} [∀ i, Fintype (H i)] {a b : Site → A} {u v : HiddenState H}

theorem total_extend {f g : HiddenState H → ℂ} (hs : S ⊆ I)
    (he : ∀ x, total S f x = total S g x) (x : HiddenState H) : total I f x = total I g x := by
  induction I using Finset.strongInductionOn generalizing x with
  | _ I ih =>
    by_cases hi : I ⊆ S
    · exact (Finset.Subset.antisymm hi hs).symm ▸ he x
    obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp hi
    have hh : S ⊆ I.erase i :=
      fun j hj => Finset.mem_erase.mpr ⟨by rintro rfl; exact hn hj,hs hj⟩
    rw [total_erase hi,total_erase hi]
    exact Finset.sum_congr rfl fun _ _ => ih _ (Finset.erase_ssubset hi) hh _

namespace Density

variable {w v : Density A H}

def Independent (S : Finset Site) (v : Density A H) : Prop :=
  ∀ a x y, (∀ i, i ∉ S → x i = y i) → v a x = v a y

omit [∀ i, Fintype (H i)] in
theorem Independent.mono (h : Independent S v) (ht : T ⊆ S) : Independent T v :=
  fun a x y he => h a x y fun i hi => he i (mt (@ht i) hi)

theorem extend_fixed (hs : S ⊆ I) (f g : Table A (HiddenState H) Y)
    (he : ∀ a x y, total S (fun z => w a z * f a z y) x =
      total S (fun z => w a z * g a z y) x) (hv : Independent S v) :
    expect (w * v) I f = expect (w * v) I g := by
  funext a x y
  rw [expect,expect]
  apply congrArg (· / _)
  apply total_extend hs
  intro u
  simp only [Pi.mul_apply,mul_right_comm (w a _) (v a _) _]
  rw [total_factor _ (v a) (hv a),total_factor _ (v a) (hv a),he]

theorem field_identity (w : Density A H) (S : Finset Site) (i : Site) (hi : i ∈ S)
    (h : Live w S) (a : Site → A) (x : HiddenState H) (y : H i) :
    total S (fun z => w a z * point i a z y) x =
    total S (fun z => w a z * field w S i a z y) x := by
  have he : ∀ u v : HiddenState H, (∀ j, j ∉ S → u j = v j) →
      field w S i a u y = field w S i a v y := by
    intro u v hu
    refine congrArg₂ (· / ·) ?_ (total_agree _ hu)
    apply total_agree
    intro j hj
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,Function.update_of_ne e]
    exact hu j fun he' => hj (Finset.mem_erase.mpr ⟨e,he'⟩)
  rw [total_factor _ _ he]
  have ht := congrFun (congrFun (congrFun (expect_point w hi) a) x) y
  rw [expect,div_eq_iff (h a x)] at ht
  exact ht.trans (mul_comm _ _)

theorem field_cavity (w : Density A H) (hi : i ∈ S) (hs : S ⊆ I) (h : Live w S)
    (hv : Independent S v) :
    field (w * v) I i = expect (w * v) I (field w S i) := by
  rw [← expect_point _ (hs hi)]
  exact extend_fixed hs _ _ (field_identity w S i hi h) hv

end Density

end UniqueCFT.Report.Polymer
end
