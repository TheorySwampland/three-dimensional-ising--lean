module

public import NonzeroQFT.AngularInduction
public import NonzeroQFT.AngularOrderingRotation

/-! Real angular strips from strictly time-ordered configurations. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom

/-- A local angular extension for configurations already sorted in the first
axis of the rotation plane. The angle is measured from the given configuration. -/
def SortedAngularStripsAt (K : CorrelationKernel) (n : ℕ) : Prop :=
  ∀ (i j : Fin 3) (hij : i ≠ j) (y : Config 2 n), StrictMono (fun a => y a i) →
    ∃ (r C : ℝ) (F : ℂ → ℂ), 0 < r ∧ 0 ≤ C ∧
      DifferentiableOn ℂ F (angularVerticalStrip 0 r) ∧
      (∀ s : ℝ, |s| < r → F s = (K n (planeConfigRotation i j hij s y) : ℂ)) ∧
      ∀ z ∈ angularVerticalStrip 0 r, ‖F z‖ ≤ C * (1 + |z.im|) * Real.exp (3 * |z.im|)

private theorem sortedAngularStrip_at_first_axis {K : CorrelationKernel} {n : ℕ}
    (hsorted : SortedAngularStripsAt K n)
    (hperm : ∀ (x : Config 2 n) (σ : Equiv.Perm (Fin n)), K n (x ∘ σ) = K n x)
    {i j : Fin 3} (hij : i ≠ j) (x : Config 2 n) (t : ℝ)
    (hi : Function.Injective (fun a => planeConfigRotation i j hij t x a i)) :
    ∃ (r C : ℝ) (F : ℂ → ℂ), 0 < r ∧ 0 ≤ C ∧
      DifferentiableOn ℂ F (angularVerticalStrip t r) ∧
      (∀ s : ℝ, |s - t| < r → F s = (K n (planeConfigRotation i j hij s x) : ℂ)) ∧
      ∀ z ∈ angularVerticalStrip t r, ‖F z‖ ≤ C * (1 + |z.im|) * Real.exp (3 * |z.im|) := by
  let X := planeConfigRotation i j hij t x
  obtain ⟨σ, hσ⟩ := exists_strictMono_time_reindex i X hi
  obtain ⟨r, C, F, hr, hC, hF, hreal, hbound⟩ := hsorted i j hij (X ∘ σ) hσ
  have hmaps : Set.MapsTo (fun z : ℂ => z - (t : ℂ)) (angularVerticalStrip t r)
      (angularVerticalStrip 0 r) := by
    intro z hz
    simpa only [mem_angularVerticalStrip, Complex.sub_re, Complex.ofReal_re, sub_zero] using hz
  refine ⟨r, C, (fun z => F (z - (t : ℂ))), hr, hC,
    hF.comp (differentiable_id.sub_const _).differentiableOn hmaps, ?_, ?_⟩
  · intro s hs
    have hrot : planeConfigRotation i j hij (s - t) (X ∘ σ) =
        planeConfigRotation i j hij s x ∘ σ := by
      funext a
      simp only [X, planeConfigRotation, rotationConfigEquiv_apply, Function.comp_apply,
        Matrix.mulVec_mulVec, ← planeRotation_add hij, sub_add_cancel]
    change F ((s : ℂ) - (t : ℂ)) = _
    rw [← Complex.ofReal_sub, hreal _ hs, hrot, hperm]
  · intro z hz
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using hbound _ (hmaps hz)

/-- A sorted strip at every strictly ordered configuration gives the angular
estimate at every angle of a generic configuration. The ordering permutation
is chosen at the real center and used throughout its chart. -/
theorem SortedAngularStripsAt.generic {K : CorrelationKernel} {n : ℕ}
    (hsorted : SortedAngularStripsAt K n)
    (hperm : ∀ (x : Config 2 n) (σ : Equiv.Perm (Fin n)), K n (x ∘ σ) = K n x) :
    GenericAngularStripsAt K n := by
  intro i j hij x hx t
  rcases hx.injective_projection_or hij t with hi | hj
  · exact sortedAngularStrip_at_first_axis hsorted hperm hij x t hi
  · have hswap (s : ℝ) :
        planeConfigRotation j i hij.symm (-s) x = planeConfigRotation i j hij s x := by
      funext a
      exact planeRotation_swap_apply hij s (x a)
    have hj' : Function.Injective (fun a => planeConfigRotation j i hij.symm (-t) x a j) := by
      simpa only [hswap t] using hj
    obtain ⟨r, C, F, hr, hC, hF, hreal, hbound⟩ :=
      sortedAngularStrip_at_first_axis hsorted hperm hij.symm x (-t) hj'
    have hmaps : Set.MapsTo (fun z : ℂ => -z) (angularVerticalStrip t r)
        (angularVerticalStrip (-t) r) := by
      intro z hz
      change |(-z).re - -t| < r
      rw [Complex.neg_re, show -z.re - -t = -(z.re - t) by ring, abs_neg]
      exact hz
    refine ⟨r, C, (fun z => F (-z)), hr, hC,
      hF.comp differentiable_id.neg.differentiableOn hmaps, ?_, ?_⟩
    · intro s hs
      have hs' : |-s - -t| < r := by
        rw [show -s - -t = -(s - t) by ring, abs_neg]
        exact hs
      change F (-(s : ℂ)) = _
      rw [← Complex.ofReal_neg, hreal _ hs', hswap s]
    · intro z hz
      simpa only [Complex.neg_im, abs_neg] using hbound _ (hmaps hz)

/-- The law's canonical density is permutation invariant, so the sorted strip
estimate supplies the generic angular estimate at the same order. -/
theorem SortedAngularStripsAt.generic_mollified {μ : FieldLaw} {n : ℕ}
    (hsorted : SortedAngularStripsAt (mollifiedDensity μ) n) :
    GenericAngularStripsAt (mollifiedDensity μ) n :=
  hsorted.generic (mollifiedDensity_permute μ)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
