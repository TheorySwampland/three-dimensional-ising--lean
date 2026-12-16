module

public import UniqueCFT.Lattice.Even.ReflectionPath
public import UniqueCFT.Lattice.TwoPoint.TestSum
public import NonzeroQFT.MirrorGeometry
import NonzeroQFT.EuclideanLatticeTranslation

/-! Normalized spin packets on the two sides of a coordinate cut.
The reflection form is evaluated on products at arbitrary finite
label sets, so cuts may have different numbers of points on their sides. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open MeasureTheory QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateMirror reflectSite reflectSite_apply)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Sliding (Observable)

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A normalized product of lattice spins at the given sites. -/
def spinProduct (ν : CriticalState) (p : NormalizationTest) (a : ℝ)
    (x : ι → Site) (σ : SpinConfiguration) : ℝ :=
  ∏ i, spinValue σ (x i) / normalization ν p a

def indexedDensity (ν : CriticalState) (p : NormalizationTest) (a : ℝ)
    (x : ι → Site) : ℝ :=
  ∫ σ, spinProduct ν p a x σ ∂ν.val.toMeasure

variable (ν : CriticalState) (p : NormalizationTest) (a : ℝ)

theorem indexedDensity_equiv (x : ι → Site) (e : κ ≃ ι) :
    indexedDensity ν p a (x ∘ e) = indexedDensity ν p a x := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun σ =>
    Fintype.prod_equiv e _ _ (fun i => rfl)

theorem indexedDensity_fin {k : ℕ} (x : Fin k → Site) :
    indexedDensity ν p a x = spinMomentDensity ν p a x := by
  simp only [indexedDensity, spinProduct, spinMomentDensity, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, integral_div]

theorem indexedDensity_translate (x : ι → Site) (d : Site) :
    indexedDensity ν p a (fun i => x i + d) = indexedDensity ν p a x := by
  let e := (Fintype.equivFin ι).symm
  rw [← indexedDensity_equiv ν p a (fun i => x i + d) e, ← indexedDensity_equiv ν p a x e,
    indexedDensity_fin, indexedDensity_fin]
  exact congrArg (fun c => c / normalization ν p a ^ Fintype.card ι)
    (ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.tupleMoment_translate ν (x ∘ e) d)

/-- Translate a packet farther into the open positive half-lattice. -/
def packet (d : Fin 3) (x : ι → Site) (hx : ∀ i, 0 < x i d) (m : ℕ) :
    Observable (coordinateMirror d) where
  obs := spinProduct ν p a (fun i => x i + Pi.single d (m : ℤ))
  cont := by
    unfold spinProduct
    apply continuous_finsetProd
    intro i _
    exact ((continuous_of_discreteTopology
      (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp
      (continuous_apply (x i + Pi.single d (m : ℤ)))).div_const _
  depends σ τ h := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have he := h (x i + Pi.single d (m : ℤ)) (by
      change 0 < (x i + Pi.single d (m : ℤ) : Site) d
      rw [Pi.add_apply, Pi.single_eq_same]
      exact add_pos_of_pos_of_nonneg (hx i) (Int.natCast_nonneg _))
    simp only [spinValue, he]

theorem packet_bounded {d : Fin 3} (x : ι → Site) (hx : ∀ i, 0 < x i d) :
    BoundedPath (packet ν p a d x hx) := by
  refine ⟨(1 / |normalization ν p a|) ^ Fintype.card ι, fun m σ => ?_⟩
  have hv (z : Site) : |spinValue σ z| = 1 := by unfold spinValue; split <;> norm_num
  simp only [packet, spinProduct, Finset.abs_prod, abs_div, hv, Finset.prod_const,
    Finset.card_univ, le_refl]

/-- The sites contributing to a reflection pairing. -/
def packetPair (d : Fin 3) (x : ι → Site) (y : κ → Site) (m n : ℕ) : ι ⊕ κ → Site :=
  Sum.elim (fun i => reflectSite d (x i + Pi.single d (m : ℤ)))
    (fun j => y j + Pi.single d (n : ℤ))

theorem pairing_eq {d : Fin 3} {x : ι → Site} {y : κ → Site}
    (hx : ∀ i, 0 < x i d) (hy : ∀ j, 0 < y j d) (m n : ℕ) :
    Observable.pair ν (packet ν p a d x hx m) (packet ν p a d y hy n) =
      indexedDensity ν p a (packetPair d x y m n) := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun σ => by
    simp only [packet, spinProduct, Fintype.prod_sum_type, packetPair,
      Sum.elim_inl, Sum.elim_inr]
    rfl

theorem packet_evenPair {d : Fin 3} {x : ι → Site} {y : κ → Site}
    (hx : ∀ i, 0 < x i d) (hy : ∀ j, 0 < y j d) :
    EvenPair ν (packet ν p a d x hx) (packet ν p a d y hy) := by
  intro i j k he
  rw [pairing_eq, pairing_eq, ← indexedDensity_translate ν p a (packetPair d x y k k)
    (Pi.single d ((k : ℤ) - i))]
  congr 1
  funext w r
  cases w <;> by_cases hr : r = d
  all_goals
    simp [packetPair, reflectSite_apply, hr]
  all_goals omega

end UniqueCFT.Sampling
end
