module

public import UniqueCFT.Entropy.Curve.CopyBase
public import UniqueCFT.Entropy.Curve.FiniteRecord

/-! Copy a finite record onto a matrix register. A spectator commutes
with the record, so its diagonal action restricts to the original one.
The coordinate projections of the register act as the given outcomes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.RecordChart

open Amplification RecordCopy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E A : VonNeumannAlgebra H} {n : ℕ} (e : RecordChart E n)

def send : H →ₗ[ℂ] Space (Fin n) H where
  toFun v := WithLp.toLp 2 (fun i => e.p i v)
  map_add' v w := PiLp.ext (fun i => (e.p i).map_add v w)
  map_smul' c v := PiLp.ext (fun i => (e.p i).map_smul c v)

theorem intact (v w : H) : inner ℂ (e.send v) (e.send w) = inner ℂ v w := by
  rw [PiLp.inner_apply]
  calc
    _ = ∑ i, inner ℂ v (e.p i w) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change inner ℂ (e.p i v) (e.p i w) = _
      rw [←ContinuousLinearMap.adjoint_inner_right,←ContinuousLinearMap.star_eq_adjoint,
        e.adjoint,←mul_apply_eq_comp,e.mul,ite_eq_left rfl]
    _ = _ := by rw [←inner_sum,←sum_apply,e.total,one_apply_eq_self]

def embed : H →ₗᵢ[ℂ] Space (Fin n) H := e.send.isometryOfInner e.intact

theorem embed_at (v : H) (i : Fin n) : e.embed v i = e.p i v := rfl

theorem diag_embed {a : H →L[ℂ] H} (ha : a ∈ E.commutant) (v : H) :
    diag (Fin n) a (e.embed v) = e.embed (a v) := by
  apply PiLp.ext
  intro i
  exact DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp ha _ (e.mem i)).symm v

theorem acts_diag {a : H →L[ℂ] H} (ha : a ∈ E.commutant) :
    Acts e.embed a (diag (Fin n) a) := by
  exact ⟨e.diag_embed ha,by rw [←diag_star]; exact e.diag_embed (star_mem ha)⟩

theorem acts_unit (i : Fin n) : Acts e.embed (e.p i) (matrixUnit i i) := by
  have he (v : H) : matrixUnit i i (e.embed v) = e.embed (e.p i v) := by
    apply PiLp.ext
    intro j
    rw [matrixUnit_apply,put_apply,e.embed_at,e.embed_at,←mul_apply_eq_comp,e.mul]
    by_cases hj : j = i
    · subst j; rw [ite_eq_left rfl,ite_eq_left rfl]
    rw [ite_eq_right hj,ite_eq_right hj,zero_apply]
  have hh : star (matrixUnit i i : Space (Fin n) H →L[ℂ] Space (Fin n) H) = matrixUnit i i := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_right ℂ
    intro w
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
      matrixUnit_apply,matrixUnit_apply,inner_put_left,inner_put_right]
  exact ⟨he,by rw [hh,e.adjoint]; exact he⟩

variable [NeZero n]

theorem record_mem (a : H →L[ℂ] H) (ha : a ∈ E) :
    a ∈ model e.embed (ancilla (Fin n) H) := by
  obtain ⟨c,rfl⟩ := e.expand a ha
  refine sum_mem fun i _ => (model _ _).smul_mem ?_ (c i)
  exact ⟨_,matrixUnit_mem i i,e.acts_unit i⟩

theorem spectator_mem (h : Apart A E) (a : H →L[ℂ] H) (ha : a ∈ A) :
    a ∈ model e.embed (lift (Fin n) A) :=
  ⟨_,diag_mem _ ha,e.acts_diag (h ha)⟩

theorem spectator_of_mem (h : Apart A E) (X : Space (Fin n) H →L[ℂ] Space (Fin n) H)
    (hX : X ∈ lift (Fin n) A) : ∃ x ∈ A, Acts e.embed x X := by
  obtain ⟨a,ha,rfl⟩ := mem_lift.mp hX
  exact ⟨_,ha,e.acts_diag (h ha)⟩

end UniqueCFT.Entropy.PulseWord.Algebra.RecordChart
end
