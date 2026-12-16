module

public import UniqueCFT.Lattice.Report.Projection.Active
public import UniqueCFT.Lattice.Report.Null.Move
import Mathlib.Tactic.Ring

/-! Passing a finite local reading through one random update. The
untouched output factors separate, while summing over the touched
outputs recovers the original conditional field reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open QFTModel.Ising3D Filter Lift Radial Null
open scoped Classical

variable {A : Type} [Fintype A] {S T J O : Finset Site} {f g : (Site → A) → ℝ}

theorem reading_mul (K : Kernel A) (a : A) (hf : Reads S f) (hg : Reads T g)
    (hd : Disjoint S T) (hs : S ⊆ J) (ht : T ⊆ J) (X : TemperedField) :
    reading K a J (fun z => f z * g z) X =
      reading K a S f X * reading K a T g X := by
  rw [← reading_eq_of_subset K a hs hf X,← reading_eq_of_subset K a ht hg X,
    reading_mean,reading_mean,reading_mean]
  let cut (S : Finset Site) := Finset.univ.filter (fun j : ↥J => j.val ∈ S)
  have hc {S : Finset Site} {f : (Site → A) → ℝ} (h : Reads S f) :
      Reads (cut S) (fun z => f (Update.fill J a z)) := by
    intro x y hxy
    apply h
    intro i hi
    by_cases hj : i ∈ J
    · simpa only [Update.fill,dite_eq_left hj] using
        hxy ⟨i,hj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    simp [Update.fill,hj]
  exact Law.array_disjoint (hc hf) (hc hg) (Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    Finset.disjoint_left.mp hd (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2) _

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    (u : Space P.menu.A) (K : Kernel P.menu.A) {g : (Site → P.menu.A) → ℝ}

/-- The fine sites on which the conditional reading actually depends. -/
def joint (S : Finset Site) := S ∪ inputs D (touched D S)

def numerator (S : Finset Site) (g : (Site → P.menu.A) → ℝ)
    (x : Site → P.menu.A) (X : TemperedField) : ℝ :=
  reading K a (joint D S) (fun z => g z * factor D u (touched D S) x z) X

theorem factor_total (O : Finset Site) (z : Site → P.menu.A) :
    ∑ x : ↥O → P.menu.A, factor D u O (Update.fill O a x) z = 1 := by
  let q := fun i : ↥O => (D.rule.update D.positive (D.gain u) P.menu.mark).rule i.val z
  refine Eq.trans ?_ (Law.array q).total
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [factor,← Finset.prod_coe_sort]
  exact Finset.prod_congr rfl fun i _ => by rw [Update.fill,dite_eq_left i.property]

theorem factor_bound (O : Finset Site) (x z : Site → P.menu.A) :
    factor D u O x z ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => (Law.positive _ _).le) (fun _ _ => Law.le_one _ _)

theorem numerator_sum (hg : Reads S g) (X : TemperedField) :
    ∑ x : ↥(touched D S) → P.menu.A,
      numerator D u K S g (Update.fill (touched D S) a x) X = reading K a S g X := by
  rw [← reading_eq_of_subset K a (show S ⊆ joint D S from Finset.subset_union_left) hg X]
  simp only [numerator,reading]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.mul_sum,← Finset.mul_sum,factor_total,mul_one]

theorem numerator_bound {B : ℝ} (hb : ∀ x, |g x| ≤ B) (S : Finset Site)
    (x : Site → P.menu.A) (X : TemperedField) :
    |numerator D u K S g x X| ≤ B := by
  refine reading_bound K a _ (fun z => ?_) X
  rw [abs_mul,abs_of_pos (factor_pos D _ x u z)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (factor_bound D u _ _ _)).trans (hb z)

theorem numerator_reads (S : Finset Site) (g : (Site → P.menu.A) → ℝ) (X : TemperedField) :
    Reads (touched D S) (fun x => numerator D u K S g x X) := by
  intro x y hxy
  apply congrArg (fun G => reading K a (joint D S) G X)
  funext z
  exact congrArg (g z * ·) (Finset.prod_congr rfl fun j hj =>
    congrArg (fun b => ((D.rule.update D.positive (D.gain u) P.menu.mark).rule j z).mass b)
      (hxy j hj))

theorem numerator_factor (hg : Reads S g) (ho : S.image (Response.Block.owner n) ⊆ O)
    (x : Site → P.menu.A) (X : TemperedField) :
    reading K a (cells n O) (fun z => g z * factor D u O x z) X =
      numerator D u K S g x X * reading K a (cells n (O \ touched D S))
        (factor D u (O \ touched D S) x) X := by
  have hs := (touched_le D S).trans ho
  have hr : Reads (joint D S) (fun z => g z * factor D u (touched D S) x z) :=
    fun z y h => congrArg₂ (· * ·) (hg z y fun j hj => h j (Finset.mem_union_left _ hj))
      (factor_reads D u _ _ z y fun j hj => h j (Finset.mem_union_right _ hj))
  have hh : joint D S ⊆ cells n O :=
    Finset.union_subset (owner_cover D ho) ((inputs_mono D hs).trans (inputs_subset D O))
  have hl := (inputs_mono D (show O \ touched D S ⊆ O from Finset.sdiff_subset)).trans
    (inputs_subset D O)
  have ht := factor_reads D u (O \ touched D S) x
  rw [reading_eq_of_subset K a (inputs_subset D _) ht,numerator,
    ← reading_mul K a hr ht (separate_inputs D O S) hh hl]
  apply congrArg (fun G => reading K a (cells n O) G X)
  funext z
  rw [mul_assoc,mul_comm (factor D u (touched D S) x z)]
  exact congrArg (g z * ·) (Finset.prod_sdiff hs).symm

end UniqueCFT.Report.Projection
end
