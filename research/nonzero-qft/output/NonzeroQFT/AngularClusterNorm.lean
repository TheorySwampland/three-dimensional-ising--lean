module

public import NonzeroQFT.AngularClusterNormData
public import NonzeroQFT.AngularClusterNormTube
public import NonzeroQFT.AngularSortedStripGram
public import NonzeroQFT.OrderedProductPhysical

/-! Imaginary-angle norm preservation for the ordered holomorphic Ising endpoint vector. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open Set NonzeroQFT OsterwalderSchraderAxiom

/-- Returning from native-frame coordinates to physical coordinates fixes every center. -/
theorem orderedPhysicalPoint_angularClusterFrameReal {k : ℕ} (i : Fin 3) (Y : Config 2 k) (a : Fin k) :
    orderedPhysicalPoint i (angularClusterFrameReal i Y a) = Y a := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨b, rfl⟩ <;>
    simp [angularClusterFrameReal]

variable {μ : FieldLaw} {M : MomentDistribution} {K : CorrelationKernel} {n : ℕ} {i j : Fin 3}
    (D : Datum μ (coordinateFieldMirror i))
    (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    (hc : ContinuousOn (K ((n + 1) + (n + 1))) {z | Function.Injective z})
    (hprev : SeparatedKernelPlaneInvariant K ((n + 1) + (n + 1))) (hij : i ≠ j)
    (V : (Fin (n + 1) → Fin 3 → ℂ) → Hilbert D)
    (hV : DifferentiableOn ℂ V (orderedPointTube n 0))
    (htrace : ∀ x : Fin (n + 1) → Fin 3 → ℝ, (fun a b => (x a b : ℂ)) ∈ orderedPointTube n 0 →
      IsPointWord D (fun a => orderedPhysicalPoint i (x a)) (V (fun a b => (x a b : ℂ))))

/-- Rotate all points of the ordered vector, identify the repeated real Gram value using
the preceding even-order field symmetry, and continue it vertically. This proves (A42)
about every real center inside the strip. -/
def angularClusterOrbit_of_orderedPoint (Y : Config 2 (n + 1)) {r γ : ℝ}
    (hr : 0 < r) (hγ : 0 < γ)
    (hY : ∀ α : ℝ, |α| < r → AngularClusterMargin i γ (planeConfigRotation i j hij α Y)) :
    AngularClusterOrbit D i j hij Y r := by
  let path := angularClusterTubePath i i j Y
  let F := V ∘ path
  have hpath := mapsTo_angularClusterTubePath_orderedPointTube (axis := i) hij (Or.inl rfl) (center := 0) hγ
    (fun α hα => hY α (by simpa only [sub_zero] using hα))
  have hF : DifferentiableOn ℂ F (angularVerticalStrip 0 r) :=
    hV.comp (differentiable_angularClusterTubePath i i j Y).differentiableOn hpath
  have hreal (α : ℝ) (hα : |α| < r) :
      IsPointWord D (planeConfigRotation i j hij α Y) (F α) := by
    let X := planeConfigRotation i j hij α Y
    have hm := hpath (show (α : ℂ) ∈ angularVerticalStrip 0 r by simpa using hα)
    rw [angularClusterTubePath_ofReal i hij Y α] at hm
    have hword := htrace (angularClusterFrameReal i X) hm
    simpa only [F, path, Function.comp_apply, angularClusterTubePath_ofReal i hij Y α,
      orderedPhysicalPoint_angularClusterFrameReal] using hword
  have hinj : Function.Injective Y := by
    have hm0 := hY 0 (by simpa using hr)
    simp only [planeConfigRotation, rotationConfigEquiv_apply, planeRotation_zero hij, Matrix.one_mulVec] at hm0
    exact fun a b hab => (hm0.strictMono hγ).injective (congrFun hab i)
  refine ⟨F, hF, hreal, fun z hz => ?_⟩
  refine norm_endpoint_eq_norm_real_of_gram hF (fun α s hα hm hp => ?_) (by simpa using hz)
  exact inner_pointWord_opposite_rotation_eq_self D hM hK hc hprev hij hinj
    (U := {β : ℝ | |β| < r}) hreal (fun β hβ a => hγ.trans_le ((hY β hβ).1 a)) hα hm hp

/-- The left and right clusters of the split use one ordered field vector and one
choice of delay-independent strip, with the native left rotation reversed. -/
def angularClusterOrbitPair_of_orderedPoint (S : AngularOrderedSplit (n + 1)) {r γ : ℝ}
    (hr : 0 < r) (hγ : 0 < γ)
    (hs : ∀ α ∈ Icc (-r) r,
      AngularClusterMargin i γ (S.leftAt i j α) ∧ AngularClusterMargin i γ (S.rightAt i j α)) :
    AngularClusterOrbit D i j hij S.left r × AngularClusterOrbit D i j hij S.right r := by
  constructor
  · apply angularClusterOrbit_of_orderedPoint D hM hK hc hprev hij V hV htrace S.left hr hγ
    intro α hα
    have hm := (hs (-α) (abs_le.mp (by simpa only [abs_neg] using hα.le))).1
    change AngularClusterMargin i γ (fun b => (planeRotation i j (- -α)).mulVec (S.left b)) at hm
    rw [neg_neg] at hm
    exact hm
  · apply angularClusterOrbit_of_orderedPoint D hM hK hc hprev hij V hV htrace S.right hr hγ
    intro α hα
    exact (hs α (abs_le.mp hα.le)).2

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
