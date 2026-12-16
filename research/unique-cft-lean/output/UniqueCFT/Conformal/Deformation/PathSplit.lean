module

public import UniqueCFT.Conformal.Deformation.PathSpace
public import UniqueCFT.Conformal.Deformation.Step
public import UniqueCFT.Observation.MaskSplit

/-!
Split a path step in its own active region. The orthogonal embedding is
the same for the two successive models and the original input. Equality
of profiles almost everywhere on the exterior is sufficient.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation.SpatialPath

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D

variable {ρ : Measure (Point 2)} {S : ℕ → Finset Site}
    (X : SpatialPath ρ S) {I : ℕ → Type} (F : ∀ n, SpatialFamily ρ (I n))
    (D : Set (Point 2))

abbrev piece (n : ℕ) := restrictedSpace (X.family F n).span D

def part (t n : ℕ) (z : ↥(S n)) : X.piece F D n :=
  restrictVector _ D (X.site F t n z)

def input (A : ∀ n, ↥(S n) → (F n).span) (n : ℕ) (z : ↥(S n)) : X.piece F D n :=
  restrictVector _ D (X.embed F n (A n z))

theorem part_ae {t : ℕ} (ht : t ≤ X.count) (n : ℕ) (z : ↥(S n)) :
    ⇑(X.part F D t n z).val =ᵐ[ρ.restrict D] X.profile t n z :=
  (restrictVector_ae _ D _).trans (ae_restrict_of_ae (X.site_ae F ht n z))

theorem input_ae (A : ∀ n, ↥(S n) → (F n).span) (n : ℕ) (z : ↥(S n)) :
    ⇑(X.input F D A n z).val =ᵐ[ρ.restrict D] ⇑(A n z).val :=
  restrictVector_ae _ D (X.embed F n (A n z))

theorem part_eq {t t' : ℕ} (ht : t ≤ X.count) (ht' : t' ≤ X.count) (n : ℕ)
    (h : ∀ z, X.profile t n z =ᵐ[ρ.restrict D] X.profile t' n z) :
    X.part F D t n = X.part F D t' n := by
  funext z
  exact Subtype.ext (Lp.ext ((X.part_ae F D ht n z).trans
    ((h z).trans (X.part_ae F D ht' n z).symm)))

variable [∀ n, Finite (I n)]

theorem split_model (hD : MeasurableSet D) (t n : ℕ) :
    splitWindow (X.family F n).span hD ∘ (X.path F).model t n =
      splitSignal (X.part F Dᶜ t n) (X.part F D t n) :=
  splitSignal_of_linear _ (w := X.site F t n) rfl (fun _ => rfl)

theorem split_input (hD : MeasurableSet D) (A : ∀ n, ↥(S n) → (F n).span) (n : ℕ) :
    splitWindow (X.family F n).span hD ∘ (X.path F).embed n ∘ Signal.linear (A n) Spin.value =
      splitSignal (X.input F Dᶜ A n) (X.input F D A n) :=
  splitSignal_of_linear _ (X.embed_linear F n (A n)) (fun _ => rfl)

/-- No inequality between finite and infinite spin laws is needed in the
box exhaustion. Each mesh has its own cutoff for geometric containment. -/
theorem step_of_cut {ν : CriticalState} {l : Filter ℕ} {Q : ℕ → ℕ → Prop}
    {t : ℕ} {C : ℝ} (hD : MeasurableSet D) (ht : t < X.count)
    (A : ∀ n, ↥(S n) → (F n).span)
    (h : ∀ n z, X.profile t n z =ᵐ[ρ.restrict Dᶜ] X.profile (t + 1) n z)
    (hQ : ∀ n, ∀ᶠ r in atTop, Q n r)
    (hb : ∀ R : ℕ → ℕ, (∀ n, Q n (R n)) → (∀ n, S n ⊆ box (R n)) →
      let e := fun n => boxExperiment (box (R n)) (X.part F Dᶜ t n) (X.input F Dᶜ A n)
        (X.part F D t n) (X.part F D (t + 1) n) (X.input F D A n)
      LimL2Bound l (fun n => (e n).inputLaw)
        (fun n y => Real.log (Mixture.density (e n).p (e n).T y) -
          Real.log (Mixture.density (e n).p (e n).S y)) C) :
    (X.path F).Step l (fun n => Spin.mass ν (S n))
      (fun n => Signal.linear (A n) Spin.value) t C := by
  refine (X.path F).step_of_box (fun n => splitWindow (X.family F n).span hD)
    (X.split_model F D hD t) ?_ (X.split_input F D hD A) hQ hb
  intro n
  exact (X.split_model F D hD (t + 1) n).trans
    (congrArg (fun a => splitSignal a (X.part F D (t + 1) n))
      (X.part_eq F Dᶜ ht.le ht n (h n)).symm)


end UniqueCFT.Observation.Deformation.SpatialPath
end
