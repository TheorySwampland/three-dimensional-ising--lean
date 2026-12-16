module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryFrequency

/-! Cone calculations in physical momenta. Every extension off the
positive cumulative-energy cone gives the same joint vector, including
for degree zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open OSReconstruction
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped SchwartzMap

variable {n : ℕ} {E : Euclidean 2} {R : WightmanFamily 2}

def PositiveMomenta (ξ : Config 2 n) : Prop :=
  momenta ξ ∈ section43PositiveEnergyRegion 2 n

theorem flatten_coordinate (ξ : Config 2 n) (i : Fin n) (j : Fin 3) :
    flattenCLEquivReal n 3 ξ (finProdFinEquiv (i,j)) = ξ i j := by
  change ξ (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = _
  rw [Equiv.symm_apply_apply]

theorem momenta_time (ξ : Config 2 n) (i : Fin n) :
    momenta ξ i 0 = ∑ j : Fin n, if i.val ≤ j.val then ξ j 0 else 0 := by
  simp only [momenta, ContinuousLinearEquiv.trans_apply,
    section43CumulativeTailMomentumCLE_apply, ite_true]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact congrArg (fun b => if i.val ≤ j.val then b else 0) (flatten_coordinate ξ j 0)

theorem totalTail_head (ξ : Config 2 (n+1)) :
    totalTail ξ = ξ 0 0 + totalTail (Fin.tail ξ) := by
  rw [totalTail, Fin.sum_univ_succ]
  rfl

theorem PositiveMomenta.total {ξ : Config 2 n} (hξ : PositiveMomenta ξ) :
    0 ≤ totalTail ξ := by
  cases n with
  | zero => simp [totalTail]
  | succ n => simpa [momenta_time, totalTail] using hξ 0

theorem PositiveMomenta.tail {ξ : Config 2 (n+1)} (hξ : PositiveMomenta ξ) :
    PositiveMomenta (Fin.tail ξ) := by
  intro i
  have h := hξ i.succ
  rw [momenta_time, Fin.sum_univ_succ] at h
  rw [momenta_time]
  simpa [Fin.tail] using h

theorem frequency_congr {φ ψ : Test 2 n}
    (he : ∀ ξ, PositiveMomenta ξ → physics φ ξ = physics ψ ξ) :
    section43FrequencyProjection 2 n φ = section43FrequencyProjection 2 n ψ := by
  apply section43PositiveEnergyQuotientMap_eq_of_eqOn_region
  intro q hq
  obtain ⟨ξ,rfl⟩ := (momenta (n := n)).surjective q
  exact (frequency_momenta φ ξ).trans ((he ξ hq).trans (frequency_momenta ψ ξ).symm)

theorem matches_of_physics {f : Source 2 n} {φ : Test 2 n}
    (he : ∀ ξ, PositiveMomenta ξ → physics φ ξ =
      section43FourierLaplaceIntegral 2 n ⟨f.f,f.ordered⟩ (momenta ξ)) :
    Matches f φ := by
  obtain ⟨ψ,hψ⟩ := matches_exists f
  refine (frequency_congr (ψ := ψ) (fun ξ hξ => ?_)).trans hψ
  rw [← frequency_momenta ψ]
  exact (he ξ hξ).trans (hψ.representative _ hξ).symm

theorem Pair.joint_congr (h : Pair E R) {φ ψ : Test 2 n}
    (he : ∀ ξ, PositiveMomenta ξ → physics φ ξ = physics ψ ξ) :
    h.joint n φ = h.joint n ψ := by
  obtain ⟨g,hg⟩ := (matches_dense 2 n).nonempty
  obtain ⟨f,hf⟩ := hg
  have hk : Matches f (φ - ψ + g) := by
    unfold Matches
    rw [map_add, map_sub, frequency_congr he, sub_self, zero_add]
    exact hf
  have hx := (h.joint_eq_ket hk).trans (h.joint_eq_ket hf).symm
  rw [map_add, map_sub, add_eq_right] at hx
  exact sub_eq_zero.mp hx

def inversePhysics {n : ℕ} : Test 2 n →L[ℂ] Test 2 n :=
  (section43FrequencyRepresentativeInv 2 n).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ momenta.symm)

theorem physics_inversePhysics (φ : Test 2 n) : physics (inversePhysics φ) = φ := by
  apply SchwartzMap.ext
  intro ξ
  rw [← frequency_momenta, inversePhysics, ContinuousLinearMap.comp_apply,
    section43FrequencyRepresentativeInv_right, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]

end UniqueCFT.GNS.Spectrum.Wick
end
