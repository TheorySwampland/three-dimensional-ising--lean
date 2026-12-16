module

public import UniqueCFT.Conformal.Modular.Tomita

/-!
# The star algebra of common vacuum representatives

The representatives on the other side multiply in reverse order. The
smooth real core belongs to this algebra by reflection at the midpoint
of the modular strip. This suffices for double-commutant generation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {A B : H →L[ℂ] H}

def Shared (M : VonNeumannAlgebra H) (Ω : H) (A : H →L[ℂ] H) : Prop :=
  A ∈ M ∧ ∃ B ∈ M.commutant, B Ω = A Ω

theorem Shared.mul (ha : Shared M Ω A) (hb : Shared M Ω B) : Shared M Ω (A*B) := by
  obtain ⟨ha,X,hX,hx⟩ := ha
  obtain ⟨hb,Y,hY,hy⟩ := hb
  refine ⟨mul_mem ha hb, Y*X, mul_mem hY hX, ?_⟩
  rw [mul_apply_eq_comp, hx, ← mul_apply_eq_comp,
    ← VonNeumannAlgebra.mem_commutant_iff.mp hY _ ha, mul_apply_eq_comp, hy]
  rfl

theorem Shared.add (ha : Shared M Ω A) (hb : Shared M Ω B) : Shared M Ω (A+B) := by
  obtain ⟨ha,X,hX,hx⟩ := ha
  obtain ⟨hb,Y,hY,hy⟩ := hb
  exact ⟨add_mem ha hb, X+Y, add_mem hX hY, by rw [add_apply, hx, hy, add_apply]⟩

def sharedAlgebra (M : VonNeumannAlgebra H) (Ω : H) :
    StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {A | Shared M Ω A ∧ Shared M Ω (star A)}
  add_mem' {A B} ha hb := ⟨ha.1.add hb.1, by rw [star_add]; exact ha.2.add hb.2⟩
  mul_mem' {A B} ha hb := ⟨ha.1.mul hb.1, by rw [star_mul]; exact hb.2.mul ha.2⟩
  star_mem' {A} ha := ⟨ha.2, by rw [star_star]; exact ha.1⟩
  algebraMap_mem' r := by
    have hm := M.toStarSubalgebra.algebraMap_mem r
    have hn := M.commutant.toStarSubalgebra.algebraMap_mem r
    exact ⟨⟨hm, _, hn, rfl⟩, ⟨star_mem hm, _, star_mem hn, rfl⟩⟩

theorem smooth_shared {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {X : ℂ → H →L[ℂ] H} (hx : SmoothFamily h h' X) :
    X 0 ∈ sharedAlgebra M Ω := by
  let J := modularConjugation (standard h h')
  have hy : J.push (X (1/2)) ∈ M.commutant := by
    rw [← conjugation_image h h']
    exact J.push_mem_image (hx.mem _)
  have hs : Shared M Ω (X 0) := by
    refine ⟨hx.mem _, _, hy, ?_⟩
    rw [J.push_apply, show J.act Ω = Ω from modularConjugation_vacuum h h', ← hx.reflect]
    exact J.twice _
  exact ⟨hs, by rw [hx.selfAdjoint.star_eq]; exact hs⟩

theorem shared_generates (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (ha : A ∈ M) :
    A ∈ (sharedAlgebra M Ω : Set (H →L[ℂ] H)).centralizer.centralizer := by
  intro B hb
  have hm : B ∈ M.commutant := by
    apply (smoothCore h h').commutant
    intro X hx
    exact DFunLike.congr_fun (hb _ (smooth_shared hx)).symm Ω
  exact (VonNeumannAlgebra.mem_commutant_iff.mp hm _ ha).symm

end UniqueCFT.Modular
end
