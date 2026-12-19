module

public import StressTensor.IsingIII.DoubleCone.Affine.Chart
public import StressTensor.IsingIII.RealTime.Main

/-! A constant frame on the two tensor indices. The change of each
component is summed on the common domain, then restricted to magnetic words. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Geometry.Wedge (conjugate)
open FieldIdentity
open RealTime (Source)
open RealTime.Schur (SymmetricGraph)
open scoped InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ} {p : NormalizationTest}
    {hσ : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    {V : GNS.space R ≃ₗᵢ[ℂ] GNS.space R}

variable {O P Q : Set (Point 2)} {D : Source hσ p ha} {M : RealTime.Unit.Model μ R p}

open QFTInfra.Foundation.Minkowski (IsProperOrthochronous metricAdjoint)
open QFTInfra.WightmanAxiom (JointField)
open RealTime (Index Smooth coordinate)
open RealTime.Oscillation (complexify)
open scoped SchwartzMap ContDiff

namespace Affine

variable {c : Chart O P} {L J : Tensor} {x : GNS.space R}

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (stressLabel)

def Covariant (D : Source hσ p ha) (M : RealTime.Unit.Model μ R p) (c : Chart O P)
    (V : GNS.space R ≃ₗᵢ[ℂ] GNS.space R) (L : Tensor) : Prop :=
  ∀ (f : Window.Test O) (x : GNS.space R), Smooth R x → ∀ i j : Fin 3,
    V (D.stress M i j (complexify f.val) x) =
      ∑ w : Index, ((L w.1 i : ℂ) * (L w.2 j : ℂ)) •
        D.stress M w.1 w.2 (complexify (c.scalar 1 one_pos f).val) (V x)

theorem covariant_one
    (h : ∀ (f : Window.Test O) (x : GNS.space R), Smooth R x → ∀ i j,
      V (D.stress M i j (complexify f.val) x) =
        D.stress M i j (complexify (c.scalar 1 one_pos f).val) (V x)) :
    Covariant D M c V 1 := by
  intro f x hx i j
  rw [h f x hx i j, Finset.sum_eq_single (i,j)]
  · simp
  · rintro ⟨u,v⟩ _ hne
    by_cases hu : u = i
    · have hv : v ≠ j := fun hv => hne (Prod.ext hu hv)
      simp [Matrix.one_apply, hv]
    · simp [Matrix.one_apply, hu]
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem stress_linear (D : Source hσ p ha) (M : RealTime.Unit.Model μ R p)
    (hx : Smooth R x) (w : Index) (s : Index → ℝ) (f : Index → RealTest) :
    D.stress M w.1 w.2 (complexify (∑ v, s v • f v)) x =
      ∑ v, (s v : ℂ) • D.stress M w.1 w.2 (complexify (f v)) x := by
  have he (a : ℝ) (u : RealTest) : complexify (a • u) = (a : ℂ) • complexify u := by
    rw [map_smul, Complex.coe_smul]
  rw [map_sum]
  change (D.matrix M w.1 w.2).test hx (∑ v, complexify (s v • f v)) = _
  simp only [he, map_sum, map_smul, RealTime.PointMatrix.test_apply]

theorem Covariant.tensor (h : Covariant D M c V L) (hl : J * L = 1) (hr : L * J = 1)
    (A : TensorTest O) (hx : Smooth R x) (hy : Smooth R (V x)) :
    V (D.tensorField M A.val x) = D.tensorField M (c.tensor L J hl hr A).val (V x) := by
  rw [D.tensor_apply M _ hx, D.tensor_apply M _ hy, map_sum]
  let F (v : Index) : Window.Test O := ⟨_, A.property v⟩
  let G (v : Index) := (c.scalar 1 one_pos (F v)).val
  calc
    _ = ∑ v : Index, ∑ w : Index, ((L w.1 v.1 : ℂ) * (L w.2 v.2 : ℂ)) •
        D.stress M w.1 w.2 (complexify (G v)) (V x) :=
          Finset.sum_congr rfl fun v _ => h (F v) x hx v.1 v.2
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      change _ = D.stress M w.1 w.2 (complexify ((c.tensor L J hl hr A).val w)) (V x)
      rw [c.tensor_sum, stress_linear D M hy w (fun v => L w.1 v.1 * L w.2 v.2) G]
      simp only [Complex.ofReal_mul]

def implement (c : Chart O P) (L J : Tensor) (hl : J * L = 1) (hr : L * J = 1)
    (V : GNS.space R ≃ₗᵢ[ℂ] GNS.space R) (σ : RealTest → RealTest) (r : ℝ) (hp : 0 < r)
    (hs : ∀ f y, σ f y = r * f (c.map.symm y))
    (hv : ∀ s, V (GNS.vector R s) = GNS.vector R (s.map σ))
    (hc : Covariant D M c V L) : Transfer D M O P := by
  have hw (s : List RealTest) (hs' : LocalWord O s) :
      V (GNS.vector R s) = GNS.vector R (s.map (Window.relabel (c.scalar r hp))) := by
    rw [hv]
    apply congrArg (GNS.vector R)
    refine List.map_congr_left fun f hf => ?_
    rw [Window.relabel_apply _ (hs' f hf)]
    exact SchwartzMap.ext fun y => (hs f y).trans (c.scalar_apply r hp ⟨f,hs' f hf⟩ y).symm
  refine ⟨V, c.scalar r hp, c.tensor L J hl hr, c.forward.openSource, c.source,
    c.forward.openTarget, c.target, hw, ?_⟩
  intro A s hs'
  refine hc.tensor hl hr A (GNS.vector_smooth R Diamond.time s) ?_
  rw [hw _ hs']
  exact GNS.vector_smooth R Diamond.time _

#check @Covariant
#print axioms Covariant
#check @covariant_one
#print axioms covariant_one
#check @Covariant.tensor
#print axioms Covariant.tensor
#check @implement
#print axioms implement

end Affine
end StressTensor.IsingIII.DoubleCone
end
