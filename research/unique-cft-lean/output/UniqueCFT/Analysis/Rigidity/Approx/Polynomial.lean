module

public import UniqueCFT.Analysis.Rigidity.Approx.Residual
public import UniqueCFT.Analysis.Rigidity.Approx.FromPoly
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-! Descend a family polynomial in the distinguished coordinate.
The coefficient ring for elimination is the convergent subalgebra.
The minimal polynomial and its leading multiplier therefore have
convergent coefficients, even though the solution is only formal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

variable {σ τ ι : Type} {p : Polynomial (MvPowerSeries σ ℂ)}

def includeSeries (σ : Type) : (convergent σ) →+* MvPowerSeries σ ℂ :=
  (convergent σ).val.toRingHom

theorem lift_coeffs (hc : ∀ j, Conv (p.coeff j)) :
    ∃ q : Polynomial (convergent σ), q.map (includeSeries σ) = p :=
  (Polynomial.mem_lifts p).mp ((Polynomial.lifts_iff_coeff_lifts p).mpr
    (fun j => ⟨⟨_,hc j⟩,rfl⟩))

theorem lift_conv (q : Polynomial (convergent σ)) (j : ℕ) :
    Conv ((q.map (includeSeries σ)).coeff j) := by
  rw [Polynomial.coeff_map]
  exact (q.coeff j).property

variable [Finite σ] {z : Option σ → MvPowerSeries τ ℂ}

def evaluate (hz : ∀ i, constantCoeff (z i) = 0) :
    (convergent σ) →+* MvPowerSeries τ ℂ :=
  (substAlgHom (R := ℂ) (hasSubst_of_constantCoeff_zero
    (fun i => hz (some i)))).toRingHom.comp (includeSeries σ)

theorem evaluate_apply (hz : ∀ i, constantCoeff (z i) = 0) (a : convergent σ) :
    evaluate hz a = subst (fun i => z (some i)) (a : MvPowerSeries σ ℂ) := by
  rw [evaluate,RingHom.comp_apply]
  exact substAlgHom_apply _ _

theorem evaluate_poly (hz : ∀ i, constantCoeff (z i) = 0) (q : Polynomial (convergent σ)) :
    subst z (fromPoly (q.map (includeSeries σ))) = q.eval₂ (evaluate hz) (z none) := by
  rw [fromPoly_subst _ hz,Polynomial.eval₂_map]
  rfl

theorem relation_of_monic (hz : ∀ i, constantCoeff (z i) = 0)
    (hp : p.Monic) (hc : ∀ j, Conv (p.coeff j)) (he : subst z (fromPoly p) = 0) :
    ∃ q : Polynomial (convergent σ), q.map (evaluate hz) ≠ 0 ∧
      q.eval₂ (evaluate hz) (z none) = 0 := by
  obtain ⟨q,rfl⟩ := lift_coeffs hc
  rw [evaluate_poly hz] at he
  have hi : Function.Injective (includeSeries σ) := fun _ _ h => Subtype.ext h
  exact ⟨q,((Polynomial.monic_of_injective hi hp).map _).ne_zero,he⟩

theorem descend_poly [Finite ι] (hz : ∀ i, constantCoeff (z i) = 0)
    (ha : ∃ p : Polynomial (MvPowerSeries σ ℂ), p.Monic ∧
      (∀ j, Conv (p.coeff j)) ∧ subst z (fromPoly p) = 0)
    (f : ι → Polynomial (MvPowerSeries σ ℂ))
    (hf : ∀ i j, Conv ((f i).coeff j)) (hr : ∀ i, subst z (fromPoly (f i)) = 0) :
    ∃ (p : Polynomial (MvPowerSeries σ ℂ)) (s : MvPowerSeries σ ℂ)
      (J : Type) (_ : Finite J) (b : J → MvPowerSeries σ ℂ),
      (∀ j, Conv (p.coeff j)) ∧ Conv s ∧ (∀ j, Conv (b j)) ∧
      subst z (fromPoly p) = 0 ∧ subst z (fromPoly p.derivative) ≠ 0 ∧
      subst (fun i => z (some i)) s ≠ 0 ∧ (∀ j, subst (fun i => z (some i)) (b j) = 0) ∧
      ∀ y : Option σ → MvPowerSeries τ ℂ, (∀ i, constantCoeff (y i) = 0) →
        subst (fun i => y (some i)) s ≠ 0 → subst y (fromPoly p) = 0 →
        (∀ j, subst (fun i => y (some i)) (b j) = 0) →
        ∀ i, subst y (fromPoly (f i)) = 0 := by
  let : IsDomain (MvPowerSeries τ ℂ) := NoZeroDivisors.to_isDomain _
  let : CharZero (MvPowerSeries τ ℂ) := ⟨fun m n h => by
    have he := congrArg (constantCoeff (σ := τ) (R := ℂ)) h
    simpa only [map_natCast,Nat.cast_inj] using he⟩
  obtain ⟨a,hm,hc,he⟩ := ha
  choose q hq using fun i => lift_coeffs (hf i)
  have ht (i : ι) : (q i).eval₂ (evaluate hz) (z none) = 0 := by
    rw [← evaluate_poly hz,hq,hr]
  obtain ⟨p,s,J,hJ,b,hp,hd,hs,hb,hu⟩ := descend (evaluate hz) (z none)
    (relation_of_monic hz hm hc he) q ht
  refine ⟨p.map (includeSeries σ),s,J,hJ,fun j => b j,lift_conv p,s.property,
    fun j => (b j).property,?_,?_,?_,?_,?_⟩
  · rw [evaluate_poly hz,hp]
  · rw [Polynomial.derivative_map,evaluate_poly hz]
    exact hd
  · rwa [← evaluate_apply hz]
  · intro j
    rw [← evaluate_apply hz,hb]
  intro y hy h₁ h₂ h₃ i
  rw [← hq i,evaluate_poly hy]
  rw [evaluate_poly hy] at h₂
  exact hu (evaluate hy) (y none) (by rwa [evaluate_apply]) h₂
    (fun j => by rw [evaluate_apply,h₃]) i

end UniqueCFT.Rigidity.Approx
end
