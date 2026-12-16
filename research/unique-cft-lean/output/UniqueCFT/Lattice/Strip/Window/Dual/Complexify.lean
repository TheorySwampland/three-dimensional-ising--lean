module

public import UniqueCFT.Lattice.Strip.Window.Interior.Density

/-! A real operator extends uniquely to the complex Hilbert space of a
real form. Commutation passes to this extension and hence to the
commutant of the full complex von Neumann algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior.RealForm

open ContinuousLinearMap

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (F : RealForm E H)

def complexify (a : E →L[ℝ] E) : H →L[ℂ] H := by
  let f := fun z : H => F.lift (a (F.proj z)) +
    Complex.I • F.lift (a (F.proj (-Complex.I • z)))
  have ha : ∀ z w, f (z + w) = f z + f w := by
    intro z w
    simp only [f, smul_add, map_add]
    exact add_add_add_comm _ _ _ _
  have hc (c : ℂ) (v : E) : f (c • F.lift v) = c • F.lift (a v) := by
    dsimp only [f]
    rw [smul_smul, F.proj_smul_lift, F.proj_smul_lift, neg_mul, Complex.neg_re,
      Complex.I_mul_re, neg_neg, map_smul, map_smul, map_smul, map_smul,
      RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_smul, mul_comm Complex.I, ← add_smul]
    exact congrArg (· • F.lift (a v)) (Complex.re_add_im c)
  refine { toFun := f, map_add' := ha, map_smul' := ?_, cont := by unfold f; fun_prop }
  intro c z
  obtain ⟨v, w, rfl⟩ := F.total z
  have hv : f (F.lift v) = F.lift (a v) := by simpa only [one_smul] using hc 1 v
  rw [smul_add, ha, smul_smul, hc, hc, ha, hv, hc]
  change _ = c • _
  rw [smul_add, smul_smul]

theorem complexify_lift (a : E →L[ℝ] E) (v : E) :
    F.complexify a (F.lift v) = F.lift (a v) := by
  change F.lift (a (F.proj (F.lift v))) +
    Complex.I • F.lift (a (F.proj (-Complex.I • F.lift v))) = _
  rw [F.retract, neg_smul, map_neg, F.orthogonal]
  simp

theorem ext_lift {X Y : H →L[ℂ] H}
    (h : ∀ v, X (F.lift v) = Y (F.lift v)) : X = Y := by
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨v, w, rfl⟩ := F.total z
  rw [map_add, map_add, map_smul, map_smul, h, h]

variable [CompleteSpace E] [CompleteSpace H]

theorem complexify_commutes {L : StarSubalgebra ℝ (E →L[ℝ] E)}
    {a : E →L[ℝ] E} (ha : a ∈ (L : Set (E →L[ℝ] E)).centralizer) :
    F.complexify a ∈ (F.hull L).commutant := by
  rw [hull, VonNeumannAlgebra.commutant_commutant, Entropy.Planar.mem_dual,
    StarMemClass.star_coe_eq, Set.union_self]
  intro X hX
  have hr : F.re X ∈ L := by
    simpa only [one_smul] using (show ∀ c : ℂ, F.re (c • X) ∈ L from hX) 1
  have hi : F.im X ∈ L := (show ∀ c : ℂ, F.re (c • X) ∈ L from hX) (-Complex.I)
  apply F.ext_lift
  intro v
  change X (F.complexify a (F.lift v)) = F.complexify a (X (F.lift v))
  rw [F.complexify_lift, F.act X (a v), F.act X v, map_add, map_smul,
    F.complexify_lift, F.complexify_lift]
  have h₁ : F.re X (a v) = a (F.re X v) := DFunLike.congr_fun (ha _ hr) v
  have h₂ : F.im X (a v) = a (F.im X v) := DFunLike.congr_fun (ha _ hi) v
  rw [h₁, h₂]

end UniqueCFT.StripWindow.Interior.RealForm
end
