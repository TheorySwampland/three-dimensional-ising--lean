module

public import UniqueCFT.Entropy.Kosaki.Physical
public import UniqueCFT.Entropy.Kosaki.WeakTransfer

/-! Direct interface from a finite square-root table and strong
conditional-density approximations to the weak entropy comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter ContinuousLinearMap Fiber
open scoped RealInnerProductSpace Topology

/-- The matrix acts on the two visible alphabets U and V. The two
exterior labels are the observed boundary B and the spectators C. -/
abbrev DoubleSpace (U V B C : Type*) := FiberSpace (B × C) (U × V)

variable {U V B C R : ℕ → Type*}
    [∀ n, Fintype (U n)] [∀ n, Fintype (V n)]
    [∀ n, Fintype (B n)] [∀ n, Fintype (C n)] [∀ n, Fintype (R n)]
    [∀ n, DecidableEq (B n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ∀ n, Matrix (U n × V n) (U n × V n) ℝ}
    {M : ∀ n, TwoCopy (ρ n) (B n) (C n) (R n)}
    {S : (∀ n, DoubleSpace (U n) (V n) (B n) (C n)) → E → Prop}
    {X Y : ∀ n, DoubleSpace (U n) (V n) (B n) (C n) →L[ℝ]
      DoubleSpace (U n) (V n) (B n) (C n)}
    {x : E →L[ℝ] E} {q : ℝ}

/-- Commutation with multiplication by the boundary labels. -/
def PreservesBoundary (X : ∀ n, DoubleSpace (U n) (V n) (B n) (C n) →L[ℝ]
    DoubleSpace (U n) (V n) (B n) (C n)) : Prop :=
  ∀ n (b : B n) v, project (U n × V n) Prod.fst b (X n v) =
    X n (project (U n × V n) Prod.fst b v)

theorem PreservesBoundary.adjoint_left (hy : PreservesBoundary Y) (hx : PreservesBoundary X) :
    PreservesBoundary (fun n => (adjoint (Y n)).comp (X n)) := by
  intro n b v
  apply ext_inner_left ℝ
  intro u
  rw [← project_symmetric, comp_apply, adjoint_inner_right, ← hy, project_symmetric,
    hx, comp_apply, adjoint_inner_right]

/-- Approximate the scalar density in its reference mean square and
pass the two finite families of boundary vectors strongly to the limit.
The observer functions may change with the lattice index. -/
def DensityRecovery (M : ∀ n, TwoCopy (ρ n) (B n) (C n) (R n))
    (S : (∀ n, DoubleSpace (U n) (V n) (B n) (C n)) → E → Prop)
    (x : E →L[ℝ] E) (q : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (m : ℕ) (h : ∀ n, Fin m → R n → ℝ)
    (f : ∀ n, Fin m → B n → U n × V n → ℝ) (a : Fin m → E) (b : Fin m → Fin m → E),
      (∀ i, S (fun n => embed (M n).g (M n).c (f n i)) (a i)) ∧
      (∀ i j, S (fun n => (M n).conditionalVector (h n) i j
        (embed (M n).g (M n).c (f n j))) (b i j)) ∧
      (∀ᶠ n in atTop, (∑ ω, (M n).p ω * ∑ u, (M n).g ω.1 u ^ 2 *
        ((M n).D ω u - separated (h n) (f n) ω u) ^ 2) ≤ η ^ 2) ∧
      dist (∑ i, ∑ j, ⟪a i, x (b i j)⟫) q ≤ η

theorem DensityRecovery.gram (h : DensityRecovery M S x q) (hx : PreservesBoundary X) :
    GramRecovery S (fun n => (M n).p) (fun n => (M n).joint) X x q := by
  intro η hη
  obtain ⟨m, a, f, l, r, hl, hr, he, hq⟩ := h η hη
  refine ⟨m, fun n => project (U n × V n) Prod.fst, a,
    fun n i => embed (M n).g (M n).c (f n i), l, r,
    fun _ => project_symmetric _, fun _ => project_idem _, hx, hl, ?_, ?_, hq⟩
  · intro i j
    simp only [TwoCopy.gramAction_eq]
    exact hr i j
  · filter_upwards [he] with n hn
    rw [TwoCopy.joint, energy_error (M n).g (M n).unit]
    exact hn

variable [CompleteSpace E] {r : (E →L[ℝ] E) →ₗ[ℝ] ℝ}

theorem jointRecovery_of_density (hx : PreservesBoundary X)
    (h : ∀ η : ℝ, 0 < η →
      ∃ (Y : ∀ n, DoubleSpace (U n) (V n) (B n) (C n) →L[ℝ]
        DoubleSpace (U n) (V n) (B n) (C n)) (y : E →L[ℝ] E),
        PreservesBoundary Y ∧ StrongAction S Y y ∧ r ((adjoint (x - y)).comp (x - y)) ≤ η ∧
        DensityRecovery M S ((adjoint y).comp x) (r ((adjoint y).comp x)) ∧
        DensityRecovery M S ((adjoint y).comp y) (r ((adjoint y).comp y))) :
    JointRecovery S (fun n => (M n).p) (fun n => (M n).joint) X x r := by
  intro η hη
  obtain ⟨Y, y, hb, hy, he, h₁, h₂⟩ := h η hη
  exact ⟨Y, y, hy, he, h₁.gram (hb.adjoint_left hx), h₂.gram (hb.adjoint_left hb)⟩

variable [∀ n, DecidableEq (U n)] [∀ n, DecidableEq (V n)]
    {T : ∀ n, Matrix (U n × V n) (U n × V n) ℝ} {Ω : E}

theorem preservesBoundary_act (T : ∀ n, Matrix (U n × V n) (U n × V n) ℝ) :
    PreservesBoundary (fun n => act (B n × C n) (T n)) :=
  fun n b v => act_project _ b (T n) v

/-- The finite algebra identities discharge all three matrix moment
identifications in the two-copy construction. -/
theorem WeakTestLimit.of_twoCopy
    (hρ : ∀ n, (ρ n).trace = 1)
    (hx : WeakPairing S (fun n => act (B n × C n) (T n)) x)
    (hs : ∀ u v a b, S u a → S v b → Tendsto (fun n => ⟪u n, v n⟫) atTop (𝓝 ⟪a, b⟫))
    (hr : ∀ A, r (adjoint A) = r A)
    (hg : DensityRecovery M S x (r x))
    (hj : JointRecovery S (fun n => (M n).p) (fun n => (M n).joint)
      (fun n => act (B n × C n) (T n)) x r)
    (hΩ : S (fun n => (M n).vacuum) Ω) (hu : ∃ u, S u (adjoint x Ω)) :
    WeakTestLimit ρ T id (r x) (r ((adjoint x).comp x)) (‖adjoint x Ω‖ ^ 2) :=
  WeakTestLimit.of_gram hx (fun n => (M n).nonneg)
    (fun n => ((M n).energy_joint.trans (hρ n)).le) hs hr
    (hg.gram (preservesBoundary_act T)) hj hΩ hu (fun n => (M n).linear (T n))
    (fun n => (M n).domain (T n)) (fun n => (M n).range (T n))

end UniqueCFT.Entropy.Kosaki
end
