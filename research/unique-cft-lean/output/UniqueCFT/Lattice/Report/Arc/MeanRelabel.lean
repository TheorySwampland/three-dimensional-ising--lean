module

public import UniqueCFT.Lattice.Report.Arc.LayerUnique
public import UniqueCFT.Lattice.Report.Arc.RelabelReverse
public import UniqueCFT.Lattice.Report.Null.StationaryLaw
public import UniqueCFT.Lattice.Report.Null.RapidMap

/-! The stationary functional is equivariant under every relabeling
of a symmetric posterior. Relabelings preserve all the defining
localization estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D Arc Radial
open scoped TensorProduct

variable {Y A : Type} [CommRing A] [Algebra ℝ A] (r : Relabel Y)

theorem Relabel.reading_continuous :
    let _ := localTopology Y
    Continuous r.reading := by
  intro _
  refine continuous_of_gauge r.reading fun p => ⟨p,1,fun F => ?_⟩
  rw [one_mul]
  refine gauge_le _ _ (apply_nonneg _ _) fun z => ?_
  cases z with
  | point x => exact gauge_bound p F (.point (r.table x))
  | variation m x y hxy =>
    have he (i) (hi : i ∈ box m) : r.table x i = r.table y i :=
      congrArg r.letter (hxy (r.site.symm i) (r.box_symm m i hi))
    exact gauge_bound p F (.variation m (r.table x) (r.table y) he)

variable [FiniteDimensional ℝ A] [Fintype Y] {b : Base A} {w : Weight} {a : Y}
    {q : A ⊗[ℝ] Space Y} {n : ℕ} {T : Reading b n Y}
    {ℓ : Local A Y →ₗ[A] A} {φ ψ : Y → Y} {ho : Odd n}

theorem StationaryLaw.relabel
    (hℓ : StationaryLaw b w a q (Posterior.reverse w a q T) φ ψ ℓ)
    (hu : UniqueStationary (Posterior.reverse w a q T))
    (hs : Posterior.Solved w a q T)
    (hp : Resampling.RegularEnergy w a q)
    (hq : r.SymmetricRing w q) (ht : T.Equivariant r ho) (F : Local A Y) :
    ℓ (r.reading.baseChange A F) = ℓ F := by
  apply (Module.finBasis ℝ A).ext_elem
  intro j
  let l := (Module.finBasis ℝ A).coord j
  let J := l.comp (ℓ.restrictScalars ℝ)
  let M := J.comp ((r.reading.baseChange A).restrictScalars ℝ) - J
  have he (X) : M X = l (ℓ (r.reading.baseChange A X)) - l (ℓ X) := rfl
  have hm : ScalarContinuous M := by
    let _ := localTopology Y
    intro c
    simp only [he,LinearMap.baseChange_tmul]
    exact ((hℓ.continuous c l).comp r.reading_continuous).sub (hℓ.continuous c l)
  have hv (X) : M (Posterior.reverse w a q T X) = M X := by
    rw [he,he,hs.relabel hp hq ht,hℓ.invariant,hℓ.invariant]
  have hz (c : A) : M (c ⊗ₜ[ℝ] one Y) = 0 := by
    have h₁ : r.reading (one Y) = one Y := rfl
    rw [he,LinearMap.baseChange_tmul,h₁,sub_self]
  exact sub_eq_zero.mp (LinearMap.congr_fun (hu M hm hv hz) F)

end UniqueCFT.Report.Null
end
