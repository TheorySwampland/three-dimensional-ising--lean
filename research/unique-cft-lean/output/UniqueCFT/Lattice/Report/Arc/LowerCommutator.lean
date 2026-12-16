module

public import UniqueCFT.Lattice.Report.Arc.MarkedCommutator

/-! Evaluate the marked commutator using a given realization of
the lower ring. The representatives and the lower score must use
the projected section and the same projected posterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Filter
open scoped Topology TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {n : ℕ} {b : Base A} {c : Base B}
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] {w : Weight} {a : Y}
    {q : A ⊗[ℝ] Space Y} {T : Reading b n Y} {D : Differential A B} {V : Local B Y}
    {H : Type} [AddCommGroup H] [Module ℝ H] {L : Local B Y →ₗ[B] Mark B H}
    {M : Mark A H →ₗ[A] Local A Y} {C : Module.End A (Mark A H)}
    {M' : Mark B H →ₗ[B] Local B Y} {C' : Module.End B (Mark B H)}
    {r : B ⊗[ℝ] Space Y} {T' : Reading c n Y}
    {ℓ : Local B Y →ₗ[B] B} {φ ψ : Y → Y}

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

def Commutes (D : Differential A B) (L : Local B Y →ₗ[B] Mark B H)
    (M : Mark A H →ₗ[A] Local A Y) (C : Module.End A (Mark A H))
    (V : Local B Y) (hn : 2 ≤ n) : Prop :=
    let P := fun j => connection D L M V (taper hn j 0)
    ∀ (v : Mark B H) (l : Mark B H →ₗ[ℝ] ℝ), Tendsto (fun j => l
      ((D.lowerMap C * P (j+1) - P j * D.lowerMap C) v)) atTop (𝓝 (l (D.dotMap C v)))

theorem lower_commutator (hn : 2 ≤ n) (h : Solved w a q T)
    (hr : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hw : WordLaw w a q q T) (hV : Ratio w a V (D.dot.rTensor _ q))
    (hL : let _ := localTopology Y; ScalarRead L)
    (hρ : D.project.toLinearMap.rTensor _ q = r)
    (hτ : T.project c D.project = T')
    (hM : D.lowerMap M = M') (hC : D.lowerMap C = C')
    (hm : ∀ v, L (M' v) = v)
    (hR : ∀ v, reverse w a q T (M v) - M (C v) ∈ Resampling.extended b w a q)
    (hz : ∀ F ∈ Resampling.extended c w a r, L F = 0)
    (hl : ∀ J, L (reverse w a r T' J) = C' (L J))
    (hs : SymmetricRows (reverse w a r T') ℓ φ ψ)
    (hv : ScalarDensity ℓ φ ψ V)
    (hi : ScalarDensity ℓ φ ψ (D.insertion c T (reverse w a r T') 0 (unit B Y)))
    (hW : RapidZero a (transported n (reverse w a r T') V
      (D.insertion c T (reverse w a r T') 0 (unit B Y)) - V))
    (hx : ∀ v, SpatialBound n L (M' v) ℓ φ ψ) :
    Commutes D L M C V hn := by
  subst r
  subst T'
  subst M'
  subst C'
  exact marked_commutator (D := D) (V := V) (ℓ := ℓ) (φ := φ) (ψ := ψ) (L := L)
    (M := M) (C := C) hn h c hr ho hw hV hL hm hR hz hl hs hv hi hW hx

end UniqueCFT.Report.Arc.Posterior
end
