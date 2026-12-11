module

public import NonGaussianQFT.Grid.Mark

/-! Local observables of a finite set of sites. Avoidance indicators span
all observables depending on finitely many membership bits. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

abbrev Obs := Finset Site → ℝ

/-- The observable only depends on the intersection with a fixed window. -/
def LocalObs (F : Obs) : Prop :=
  ∃ S : Finset Site, ∀ A : Finset Site, F A = F (A ∩ S)

def avoids (W : Finset Site) : Obs := fun A => if Disjoint A W then 1 else 0

def visits (x : Site) : Obs := fun A => if x ∈ A then 1 else 0

theorem avoids_translate (z : Site) (W A : Finset Site) :
    avoids W (translate z A) = avoids (translate (-z) W) A := by
  have hd : Disjoint (translate z A) W ↔ Disjoint A (translate (-z) W) := by
    rw [Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · intro h x hx hxw
      exact h (add_mem_translate.mpr hx) (by simpa [mem_translate] using hxw)
    · intro h x hx hxw
      exact h (mem_translate.mp hx) (by simpa [mem_translate] using hxw)
  simp only [avoids, hd]

namespace LocalObs

variable {F H : Obs} {ι : Type*}

theorem const (c : ℝ) : LocalObs (fun _ => c) := ⟨∅, fun _ => rfl⟩

theorem restrict (F : Obs) (S : Finset Site) : LocalObs (fun A => F (A ∩ S)) :=
  ⟨S, fun A => by simp⟩

theorem avoids (W : Finset Site) : LocalObs (Grid.avoids W) := by
  refine ⟨W, fun A => ?_⟩
  have hd : Disjoint A W ↔ Disjoint (A ∩ W) W := by
    rw [Finset.disjoint_left, Finset.disjoint_left]
    exact ⟨fun h _ ha => h (Finset.mem_inter.mp ha).1,
      fun h _ ha hw => h (Finset.mem_inter.mpr ⟨ha, hw⟩) hw⟩
  exact if_congr hd rfl rfl

theorem visits (x : Site) : LocalObs (Grid.visits x) :=
  ⟨{x}, fun A => by simp [Grid.visits]⟩

theorem comp (hf : LocalObs F) (g : ℝ → ℝ) : LocalObs (fun A => g (F A)) := by
  obtain ⟨S, hs⟩ := hf
  exact ⟨S, fun A => congrArg g (hs A)⟩

theorem comp₂ (hf : LocalObs F) (hh : LocalObs H) (g : ℝ → ℝ → ℝ) :
    LocalObs (fun A => g (F A) (H A)) := by
  obtain ⟨S, hs⟩ := hf
  obtain ⟨T, ht⟩ := hh
  refine ⟨S ∪ T, fun A => ?_⟩
  dsimp only
  rw [hs A, ht A, hs (A ∩ (S ∪ T)), ht (A ∩ (S ∪ T)), Finset.inter_assoc,
    Finset.inter_eq_right.mpr Finset.subset_union_left, Finset.inter_assoc,
    Finset.inter_eq_right.mpr Finset.subset_union_right]

theorem add (hf : LocalObs F) (hh : LocalObs H) : LocalObs (fun A => F A + H A) :=
  hf.comp₂ hh (· + ·)

theorem sub (hf : LocalObs F) (hh : LocalObs H) : LocalObs (fun A => F A - H A) :=
  hf.comp₂ hh (· - ·)

theorem mul (hf : LocalObs F) (hh : LocalObs H) : LocalObs (fun A => F A * H A) :=
  hf.comp₂ hh (· * ·)

theorem const_mul (hf : LocalObs F) (c : ℝ) : LocalObs (fun A => c * F A) := hf.comp (c * ·)

theorem mul_const (hf : LocalObs F) (c : ℝ) : LocalObs (fun A => F A * c) := hf.comp (· * c)

theorem sum (S : Finset ι) (f : ι → Obs) (hf : ∀ i ∈ S, LocalObs (f i)) :
    LocalObs (fun A => ∑ i ∈ S, f i A) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const 0
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem prod (S : Finset ι) (f : ι → Obs) (hf : ∀ i ∈ S, LocalObs (f i)) :
    LocalObs (fun A => ∏ i ∈ S, f i A) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const 1
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem translate (hf : LocalObs F) (z : Site) : LocalObs (fun A => F (Grid.translate z A)) := by
  obtain ⟨S, hs⟩ := hf
  refine ⟨Grid.translate (-z) S, fun A => ?_⟩
  dsimp only
  rw [translate_inter, translate_translate, neg_add_cancel, translate_zero]
  exact hs _

/-- Reduce a linear identity or convergence assertion for local observables
to avoidance tests. At each site the two possible values are represented by
the value when present and a correction when absent. -/
theorem induction_on {P : Obs → Prop} (hf : LocalObs F)
    (ha : ∀ W, P (Grid.avoids W))
    (hc : ∀ (c : ℝ) (f : Obs), P f → P (fun A => c * f A))
    (hs : ∀ f g : Obs, P f → P g → P (fun A => f A + g A)) : P F := by
  have aux (S : Finset Site) (f : Obs) (W : Finset Site) :
      P (fun A => f (A ∩ S) * Grid.avoids W A) := by
    induction S using Finset.induction_on generalizing f W with
    | empty => simpa using hc (f ∅) _ (ha W)
    | insert x S _ ih =>
      have hi := hs _ _ (ih (fun A => f (insert x A)) W)
        (ih (fun A => f A - f (insert x A)) (insert x W))
      refine Eq.mp (congrArg P ?_) hi
      funext A
      by_cases hx : x ∈ A
      · have he : A ∩ insert x S = insert x (A ∩ S) := by
          ext y
          by_cases hy : y = x <;> simp [hy, hx]
        simp [he, Grid.avoids, Finset.disjoint_insert_right, hx]
      · have he : A ∩ insert x S = A ∩ S := by
          ext y
          by_cases hy : y = x <;> simp [hy, hx]
        simp only [he, Grid.avoids, Finset.disjoint_insert_right, hx, not_false_eq_true, true_and]
        ring
  obtain ⟨S, hS⟩ := hf
  have he : (fun A => F (A ∩ S) * Grid.avoids ∅ A) = F := by
    funext A
    simp only [Grid.avoids, Finset.disjoint_empty_right, ite_true, mul_one]
    exact (hS A).symm
  exact he ▸ aux S F ∅

end LocalObs
end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
end
