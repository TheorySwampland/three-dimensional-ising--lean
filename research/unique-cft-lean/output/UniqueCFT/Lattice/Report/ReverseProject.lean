module

public import UniqueCFT.Lattice.Report.ReverseFlat

/-! Projection of a conditional fine-alphabet mean to any table
containing the observed inputs and the tested letters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Update

open QFTModel.Ising3D
open Instrument (restrictReading projection_average)
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B]
    {c : Site → Site} (T : Update c A B)
    (K : Site → Instrument A) (a : A) {J D S O : Finset Site} {f : (Site → A) → ℝ}

/-- Evaluate the fine-letter expectation at fixed microscopic spins,
having conditioned on the finite record y on O. -/
def posteriorAt (J O : Finset Site) (y : Site → B) (f : (Site → A) → ℝ)
    (σ : SpinConfiguration) : ℝ :=
  (((Instrument.array (fun j : ↥J => K j.val)).kernel σ).observed
    (T.compile J a).law O y).mean (fun x => f (fill J a x))

omit [Fintype A] in
theorem inputs_mono {I X : Type} {g : I → X} (T : Update g A B) {S O : Finset X}
    (h : S ⊆ O) : T.inputs S ⊆ T.inputs O := by
  intro i hi
  obtain ⟨j,hj,hm⟩ := Finset.mem_biUnion.mp hi
  exact T.subset_inputs (h hj) hm

omit [Fintype A] in
theorem fill_copy (h : D ⊆ J) (x : ↥J → A) {i : Site} (hi : i ∈ D) :
    fill J a x i = fill D a (fun j => x ⟨j.val,h j.property⟩) i := by
  simp only [fill, dite_eq_left hi, dite_eq_left (h hi)]

omit [Fintype A] in
theorem compile_projection (h : D ⊆ J) (ho : T.inputs O ⊆ D)
    (x : ↥J → A) (y : Site → B) :
    (T.compile J a).probability O y x =
      restrictReading h ((T.compile D a).probability O y) x := by
  refine Finset.prod_congr rfl fun i hi => congrArg (fun p : Law B => p.mass (y i))
    (T.local_rule i _ _ ?_)
  exact fun _ hj => fill_copy a h x (ho (T.subset_inputs hi hj))

theorem project (h : D ⊆ J) (hs : S ⊆ D) (ho : T.inputs O ⊆ D) (hf : Reads S f)
    (y : Site → B) (σ : SpinConfiguration) :
    T.posteriorAt K a J O y f σ = T.posteriorAt K a D O y f σ := by
  let q := fun (J : Finset Site) => (Instrument.array (fun j : ↥J => K j.val)).kernel σ
  let p := fun (J : Finset Site) => (T.compile J a).probability O y
  have h₁ : (q J).mean (p J) = (q D).mean (p D) := by
    rw [show p J = restrictReading h (p D) from funext (fun x => T.compile_projection a h ho x y)]
    exact projection_average K h (p D) σ
  have h₂ : (q J).mean (fun x => p J x * f (fill J a x)) =
      (q D).mean (fun x => p D x * f (fill D a x)) := by
    rw [← show (q J).mean (restrictReading h (fun x => p D x * f (fill D a x))) =
        (q D).mean (fun x => p D x * f (fill D a x)) from projection_average K h _ σ]
    apply congrArg (q J).mean
    funext x
    exact congrArg₂ (· * ·) (T.compile_projection a h ho x y)
      (hf _ _ (fun _ hi => fill_copy a h x (hs hi)))
  unfold posteriorAt Law.observed
  rw [Law.tilt_mean, Law.tilt_mean]
  exact congrArg₂ (· / ·) h₂ h₁

theorem posteriorAt_bound (J O : Finset Site) (y : Site → B) (hf : ∀ x, |f x| ≤ 1)
    (σ : SpinConfiguration) : |T.posteriorAt K a J O y f σ| ≤ 1 :=
  Law.abs_mean_bound _ (fun _ => hf _)

theorem posteriorAt_congr (J : Finset Site) {x y : Site → B} (h : ∀ i ∈ O, x i = y i)
    (f : (Site → A) → ℝ) :
    T.posteriorAt K a J O x f = T.posteriorAt K a J O y f := by
  funext σ
  have he : O.restrict x = O.restrict y := funext fun i => h i.val i.property
  unfold posteriorAt
  rw [← BlockRule.report_posterior, ← BlockRule.report_posterior, he]

end UniqueCFT.Report.Update
end
