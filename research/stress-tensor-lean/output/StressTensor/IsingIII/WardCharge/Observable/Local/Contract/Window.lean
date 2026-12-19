module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Contract.Charge
public import StressTensor.IsingIII.WardCharge.Observable.Local.Contract.Cutoff
public import StressTensor.IsingIII.WardCharge.Observable.Local.Current.Main

/-! Window independence of the local Ward variation as an endomorphism of
the joint domain. The current is tested between arbitrary domain vectors,
so no continuity of an unbounded operator on the ambient space is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Contract

open QFTInfra.Foundation (Point)
open QFTInfra.Foundation.Minkowski (Spacelike)
open QFTInfra.WightmanAxiom (JointField)
open QFTModel.Ising3D (RealTest)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (doubleCone)
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Λ : Type*} {Y : JointField 2 H Λ} {τ : JointField.TensorLabel 2 Λ}
    {C : Set (Point 2)} {h h' : Current.Time} {η η' : Current.Space}

theorem weight_support (X : Point 2 → Fin 3 → ℂ) (j : Fin 3) (g : Current.Test) :
    tsupport ⇑(weight X j g) ⊆ tsupport ⇑g :=
  (SchwartzMap.tsupport_smulLeftCLM_subset (fun y => X y j) g).trans Set.inter_subset_left

/-- The contracted current is local relative to every label of the joint field. -/
theorem current_commute (hl : Y.IsLocal) (τ : JointField.TensorLabel 2 Λ)
    (X : Point 2 → Fin 3 → ℂ) (i : Fin 3) (a : Λ) (g f : Current.Test)
    (hs : ∀ y ∈ tsupport ⇑g, ∀ x ∈ tsupport ⇑f, Spacelike (y - x)) :
    Commute (current (fun i j => Y.act (τ i j)) X i g) (Y.act a f) := by
  rw [current_apply]
  unfold Commute SemiconjBy
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => LinearMap.ext ?_
  exact hl (τ i j) a (weight X j g) f (fun y hy => hs y (weight_support X j g hy))

/-- Test the operator-valued commutator against any two domain vectors. -/
theorem variation_eq_of_commute (hc : Y.ConservedTensor τ) (k : Fin 10)
    (A : Module.End ℂ Y.domain) (hC : IsCompact C)
    (hA : ∀ g : Current.Test, HasCompactSupport ⇑g →
      (∀ y ∈ tsupport ⇑g, ∀ x ∈ C, Spacelike (y - x)) →
        ∀ i, Commute (current (fun i j => Y.act (τ i j)) (realBasis k) i g) A)
    (hu : Current.Admissible C h η) (hv : Current.Admissible C h' η') :
    variation (charge Y τ k h η) A = variation (charge Y τ k h' η') A := by
  refine LinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  let L : Module.End ℂ Y.domain →ₗ[ℂ] ℂ :=
    (innerSL ℂ x).toLinearMap.comp (LinearMap.applyₗ y)
  let V : Module.End ℂ Y.domain →ₗ[ℂ] Module.End ℂ Y.domain :=
    Complex.I • (LinearMap.mulRight ℂ A - LinearMap.mulLeft ℂ A)
  let J : Current.Functional := fun i =>
    (L.comp V).comp (current (fun i j => Y.act (τ i j)) (realBasis k) i)
  have hJ : Current.Conserved J := by
    intro g _
    have he := congrArg (L.comp V) (realBasis_conserved hc k g)
    rw [map_sum] at he
    exact he
  have hloc : Current.LocalOn J C := by
    intro g hg hs i
    change L (variation (current (fun i j => Y.act (τ i j)) (realBasis k) i g) A) = 0
    rw [variation, (hA g hg hs i).eq, sub_self, smul_zero, map_zero]
  exact Current.charge_eq hC hJ hloc hu hv

/-- Both real and imaginary parts may occupy the local slot. -/
theorem variation_eq_complex (hc : Y.ConservedTensor τ) (hl : Y.IsLocal)
    (k : Fin 10) (a : Λ) (f : Current.Test) (hf : HasCompactSupport ⇑f)
    (hu : Current.Admissible (tsupport ⇑f) h η)
    (hv : Current.Admissible (tsupport ⇑f) h' η') :
    variation (charge Y τ k h η) (Y.act a f) =
      variation (charge Y τ k h' η') (Y.act a f) :=
  variation_eq_of_commute hc k _ hf.isCompact
    (fun g _ hs i => current_commute hl τ _ i a g f hs) hu hv

theorem complexify_support (f : RealTest) :
    tsupport ⇑(JointField.complexify f) = tsupport ⇑f := by
  apply congrArg closure
  ext x
  change (f x : ℂ) ≠ 0 ↔ f x ≠ 0
  exact not_congr Complex.ofReal_eq_zero

/-- A real local letter has a window-independent Ward variation. -/
theorem variation_eq (hc : Y.ConservedTensor τ) (hl : Y.IsLocal)
    (k : Fin 10) (a : Λ) (f : RealTest) (hf : HasCompactSupport ⇑f)
    (hu : Current.Admissible (tsupport ⇑f) h η)
    (hv : Current.Admissible (tsupport ⇑f) h' η') :
    variation (charge Y τ k h η) (Y.act a (JointField.complexify f)) =
      variation (charge Y τ k h' η') (Y.act a (JointField.complexify f)) := by
  refine variation_eq_complex hc hl k a _ ?_ ?_ ?_
  · change IsCompact (tsupport ⇑(JointField.complexify f))
    rw [complexify_support]
    exact hf
  · rwa [complexify_support]
  · rwa [complexify_support]

/-- One pair of windows works simultaneously for all letters of an arbitrary
finite local word. The surrounding set itself need not be compact. -/
theorem variation_word_eq (hc : Y.ConservedTensor τ) (hl : Y.IsLocal)
    (k : Fin 10) (w : List (JointField.Letter 2 Λ)) (hw : JointField.IsLocalWord C w)
    (hu : Current.Admissible C h η) (hv : Current.Admissible C h' η') :
    variation (charge Y τ k h η) (Y.word w) =
      variation (charge Y τ k h' η') (Y.word w) := by
  induction w with
  | nil => simp [JointField.word, variation]
  | cons a w ih =>
    have ha := hw a (List.mem_cons_self ..)
    have he := variation_eq_complex hc hl k a.1 a.2 ha.1
      (admissible_mono ha.2 hu) (admissible_mono ha.2 hv)
    have ht := ih (fun b hb => hw b (List.mem_cons_of_mem a hb))
    rw [show Y.word (a :: w) = Y.act a.1 a.2 * Y.word w from rfl,
      variation_mul, variation_mul, he, ht]

/-- A single choice of window on a double cone serves all ten generators
and every finite word localized in that cone. -/
theorem exists_doubleCone_charge (hc : Y.ConservedTensor τ) (hl : Y.IsLocal)
    (p q : Point 2) :
    ∃ h η, Current.Admissible (doubleCone p q) h η ∧
      ∀ (k : Fin 10) (w : List (JointField.Letter 2 Λ)), JointField.IsLocalWord (doubleCone p q) w →
        ∀ h' η', Current.Admissible (doubleCone p q) h' η' →
          variation (charge Y τ k h η) (Y.word w) =
            variation (charge Y τ k h' η') (Y.word w) := by
  obtain ⟨h,η,hu⟩ := exists_doubleCone_window p q
  exact ⟨h,η,hu,fun k w hw _ _ hv => variation_word_eq hc hl k w hw hu hv⟩

#check @weight_support
#print axioms weight_support
#check @current_commute
#print axioms current_commute
#check @variation_eq_of_commute
#print axioms variation_eq_of_commute
#check @variation_eq_complex
#print axioms variation_eq_complex
#check @complexify_support
#print axioms complexify_support
#check @variation_eq
#print axioms variation_eq
#check @variation_word_eq
#print axioms variation_word_eq
#check @exists_doubleCone_charge
#print axioms exists_doubleCone_charge

end StressTensor.IsingIII.WardCharge.Observable.Local.Contract
end
