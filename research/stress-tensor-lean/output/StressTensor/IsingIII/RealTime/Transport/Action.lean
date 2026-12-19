module

public import StressTensor.IsingIII.RealTime.Transport.Moment
public import StressTensor.IsingIII.RealTime.Motion.Action
public import StressTensor.IsingIII.RealTime.Joint.Locality
public import StressTensor.IsingIII.RealTime.Spectrum.Joint
import Mathlib.Tactic.NormNum

/-! A real magnetic word on each side of one complex stress test
determines the action on the word domain. Testing the conjugate
smearing on the same words then determines the action on the entire
smooth domain. Only Hilbert-space density of magnetic words is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Transport

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily JointField JointDistribution)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT
open StressTensor.IsingIII.RealTime.Oscillation (complexify conjugate)
open scoped InnerProductSpace ComplexConjugate SchwartzMap
open QFTInfra.Foundation.Minkowski Matrix

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p)

/-- Move the real magnetic prefix of the word to the first argument. -/
theorem left_word (u : List RealTest) (w : List (JointField.Letter 2 Label)) :
    ⟪(D.joint M).vacuum.val, (D.joint M).vector (letters u.reverse ++ w)⟫_ℂ =
      ⟪GNS.vector R u, (D.joint M).vector w⟫_ℂ := by
  induction u generalizing w with
  | nil => rfl
  | cons f u ih =>
    have he : letters (f :: u).reverse ++ w =
        letters u.reverse ++ (none,complexify f) :: w := by
      simp [letters, List.reverse_cons]
    rw [he, ih, D.joint_cons M none, ← Chain.magnetic_word h ha M f u]
    have hw : Smooth R ((D.joint M).vector w) :=
      ((D.joint M).word w (D.joint M).vacuum).property
    have hp := (Chain.magneticMatrix_hermitian h ha M).pair (complexify f)
      (GNS.vector_smooth R Diamond.time u) hw
    rw [Oscillation.conjugate_complexify] at hp
    exact hp

theorem middle (u v : List RealTest) (σ : RealTest → RealTest)
    (f : 𝓢(Point 2, ℂ)) (i j : Fin 3) :
    D.wightman M _ (mark (position u.reverse v) i j)
      (SchwartzMap.productTensor (surround u.reverse v σ f)) =
      ⟪GNS.vector R (u.map σ), D.stress M i j f (GNS.vector R (v.map σ))⟫_ℂ := by
  have hr : (D.joint M).vector (letters (v.map σ)) = GNS.vector R (v.map σ) :=
    D.joint_original M _
  rw [D.joint_represents M _ (mark (position u.reverse v) i j) (surround u.reverse v σ f)
      (SchwartzMap.productTensor (surround u.reverse v σ f)) (fun _ => by
        rw [SchwartzMap.productTensor_apply]), JointField.wordVector, marked_list,
    List.map_reverse, left_word, D.joint_cons, hr]
  rfl

variable (U : GNS.space R ≃ₗᵢ[ℂ] GNS.space R) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (q : Point 2 → Point 2) (c : ℝ) (σ : RealTest → RealTest)

theorem matrix
    (hσ : ∀ (f : RealTest) (x : Point 2), σ f x = c * f (q x))
    (hW : Moments (D.wightman M) L q c)
    (u v : List RealTest) (f g : 𝓢(Point 2, ℂ)) (hg : ∀ x, g x = f (q x)) (i j : Fin 3) :
    ⟪GNS.vector R u, D.stress M i j f (GNS.vector R v)⟫_ℂ =
      ∑ a, ∑ b, ((L a i : ℂ) * (L b j : ℂ)) *
        ⟪GNS.vector R (u.map σ), D.stress M a b g (GNS.vector R (v.map σ))⟫_ℂ := by
  have he := hW _ (position u.reverse v) (surround u.reverse v id f) (surround u.reverse v σ g)
    (surround_transform u.reverse v σ hσ hg) i j
  simpa only [middle, List.map_id] using he

/-- The images of magnetic words under this unitary remain total. -/
theorem transformed_ext {x y : GNS.space R}
    (he : ∀ u, ⟪U (GNS.vector R u), x⟫_ℂ = ⟪U (GNS.vector R u), y⟫_ℂ) : x = y := by
  apply U.symm.injective
  apply (GNS.family R).eq_of_vector_inner
  intro u
  change ⟪GNS.vector R u, U.symm x⟫_ℂ = ⟪GNS.vector R u, U.symm y⟫_ℂ
  rw [← U.inner_map_map (GNS.vector R u) (U.symm x),
    ← U.inner_map_map (GNS.vector R u) (U.symm y), U.apply_symm_apply, U.apply_symm_apply]
  exact he u

theorem tensor_word
    (hword : ∀ v : List RealTest, U (GNS.vector R v) = GNS.vector R (v.map σ))
    (hσ : ∀ (f : RealTest) (x : Point 2), σ f x = c * f (q x))
    (hW : Moments (D.wightman M) L q c) (v : List RealTest)
    (f g : 𝓢(Point 2, ℂ)) (hg : ∀ x, g x = f (q x)) (i j : Fin 3) :
    U (D.stress M i j f (GNS.vector R v)) =
      ∑ a, ∑ b, ((L a i : ℂ) * (L b j : ℂ)) • D.stress M a b g (U (GNS.vector R v)) := by
  refine transformed_ext U fun u => ?_
  rw [U.inner_map_map, hword u, hword v]
  simp only [inner_sum, inner_smul_right]
  exact matrix D M L q c σ hσ hW u v f g hg i j

theorem magnetic_word (h : IsMagneticCFTLimit ν z μ R Δ) (ha : IsVanishingMesh a)
    (M : Unit.Model μ R p)
    (hword : ∀ v : List RealTest, U (GNS.vector R v) = GNS.vector R (v.map σ))
    (hσ : ∀ (f : RealTest) (x : Point 2), σ f x = c * f (q x))
    (v : List RealTest) (f g : 𝓢(Point 2, ℂ))
    (hg : ∀ x, g x = (c : ℂ) * f (q x)) :
    U (Chain.magneticField h ha M f (GNS.vector R v)) =
      Chain.magneticField h ha M g (U (GNS.vector R v)) := by
  let P := Chain.magneticMatrix h ha M
  have hv := GNS.vector_smooth R Diamond.time v
  have hu : Smooth R (U (GNS.vector R v)) := by
    rw [hword]
    exact GNS.vector_smooth R Diamond.time _
  have hr (r : RealTest) : U (P.field (complexify r) (GNS.vector R v)) =
      P.field (complexify (σ r)) (U (GNS.vector R v)) := by
    change U (Chain.magneticField h ha M (complexify r) (GNS.vector R v)) =
      Chain.magneticField h ha M (complexify (σ r)) (U (GNS.vector R v))
    rw [Chain.magnetic_word, hword, List.map_cons, hword, Chain.magnetic_word]
  let r : RealTest := SchwartzMap.postcompCLM Complex.reCLM f
  let s : RealTest := SchwartzMap.postcompCLM Complex.imCLM f
  have hf : f = complexify r + Complex.I • complexify s := by
    ext x
    change f x = ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  have hk : g = complexify (σ r) + Complex.I • complexify (σ s) := by
    ext x
    change g x = (σ r x : ℂ) + Complex.I * (σ s x : ℂ)
    rw [hg, hσ, hσ, Complex.ofReal_mul, Complex.ofReal_mul]
    change (c : ℂ) * f (q x) = (c : ℂ) * ((f (q x)).re : ℂ) +
      Complex.I * ((c : ℂ) * ((f (q x)).im : ℂ))
    rw [mul_left_comm Complex.I (c : ℂ), ← mul_add, mul_comm Complex.I, Complex.re_add_im]
  change U (P.field f (GNS.vector R v)) = P.field g (U (GNS.vector R v))
  rw [hf, hk, P.test_add _ _ hv, P.test_smul _ _ hv, map_add, map_smul,
    P.test_add _ _ hu, P.test_smul _ _ hu, hr, hr]

/-- Use the conjugate smearing on the transformed total set. No estimate
for the graph norm of the Lorentz or dilation operator is needed. -/
theorem magnetic
    (hU : (D.joint M).Preserves U)
    (hword : ∀ v : List RealTest, U (GNS.vector R v) = GNS.vector R (v.map σ))
    (hσ : ∀ (f : RealTest) (x : Point 2), σ f x = c * f (q x))
    (f g : 𝓢(Point 2, ℂ)) (hg : ∀ x, g x = (c : ℂ) * f (q x))
    {x : GNS.space R} (hx : Smooth R x) :
    U (Chain.magneticField h ha M f x) = Chain.magneticField h ha M g (U x) := by
  have hy : Smooth R (U x) := (hU.domain _).mpr hx
  have hc : ∀ z, conjugate g z = (c : ℂ) * conjugate f (q z) := by
    intro z
    rw [Oscillation.conjugate_apply, hg, map_mul, Complex.conj_ofReal,
      Oscillation.conjugate_apply]
  refine transformed_ext U fun v => ?_
  have hv := GNS.vector_smooth R Diamond.time v
  have hu : Smooth R (U (GNS.vector R v)) := (hU.domain _).mpr hv
  have hp := Chain.magneticMatrix_hermitian h ha M
  rw [U.inner_map_map, hp.pair f hv hx,
    ← U.inner_map_map (Chain.magneticField h ha M (conjugate f) (GNS.vector R v)) x,
    magnetic_word U q c σ h ha M hword hσ v (conjugate f) (conjugate g) hc]
  exact (hp.pair g hu hy).symm

/-- Transport one tensor insertion on the full smooth domain. The
coefficients are real, so passing the matrix sum through the first
argument of the inner product leaves them unchanged. -/
theorem tensor
    (hU : (D.joint M).Preserves U)
    (hword : ∀ v : List RealTest, U (GNS.vector R v) = GNS.vector R (v.map σ))
    (hσ : ∀ (f : RealTest) (x : Point 2), σ f x = c * f (q x))
    (hW : Moments (D.wightman M) L q c)
    (f g : 𝓢(Point 2, ℂ)) (hg : ∀ x, g x = f (q x))
    {x : GNS.space R} (hx : Smooth R x) (i j : Fin 3) :
    U (D.stress M i j f x) =
      ∑ a, ∑ b, ((L a i : ℂ) * (L b j : ℂ)) • D.stress M a b g (U x) := by
  have hy : Smooth R (U x) := (hU.domain _).mpr hx
  have hc : ∀ z, conjugate g z = conjugate f (q z) := by
    intro z
    rw [Oscillation.conjugate_apply, hg, Oscillation.conjugate_apply]
  refine transformed_ext U fun v => ?_
  have hv := GNS.vector_smooth R Diamond.time v
  have hu : Smooth R (U (GNS.vector R v)) := (hU.domain _).mpr hv
  rw [U.inner_map_map, (D.hermitian M i j).pair f hv hx,
    ← U.inner_map_map (D.stress M i j (conjugate f) (GNS.vector R v)) x,
    tensor_word D M U L q c σ hword hσ hW v (conjugate f) (conjugate g) hc i j]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact congrArg (_ * ·) ((D.hermitian M a b).pair g hu hy).symm

theorem lorentz
    (hU : (D.joint M).Preserves U)
    (hword : ∀ v : List RealTest, U (GNS.vector R v) = GNS.vector R (v.map σ))
    (hσ : ∀ (f : RealTest) (x : Point 2), σ f x = f (metricAdjoint L *ᵥ x))
    (hW : Moments (D.wightman M) L (metricAdjoint L).mulVec 1) :
    (D.joint M).TransformsScalar U L none ∧
      (D.joint M).TransformsTensor U L stressLabel := by
  have hσ' : ∀ (f : RealTest) (x : Point 2), σ f x = (1 : ℝ) * f (metricAdjoint L *ᵥ x) :=
    fun f x => (hσ f x).trans (one_mul _).symm
  constructor
  · intro f g hg x y hxy
    rw [D.joint_magnetic, D.joint_magnetic, ← hxy]
    exact magnetic D M U (metricAdjoint L).mulVec 1 σ hU hword hσ' f g
      (by simpa only [Complex.ofReal_one, one_mul] using hg) x.property
  · intro f g hg x y hxy i j
    simp only [stressLabel, D.joint_stress, ← hxy]
    exact tensor D M U L (metricAdjoint L).mulVec 1 σ hU hword hσ' hW f g hg x.property i j

theorem identity_action (A : Fin 3 → Fin 3 → GNS.space R) (i j : Fin 3) :
    (∑ a, ∑ b, (((1 : Matrix (Fin 3) (Fin 3) ℝ) a i : ℂ) *
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) b j : ℂ)) • A a b) = A i j := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · intro a _ ha
    simp [Matrix.one_apply, ha]
  · simp

/-- The spacetime dimension exactly cancels the stress dimension.
Only the original magnetic label has the remaining weight. -/
theorem scale (r : ℝ) (σ : RealTest → RealTest) (hr : 0 < r)
    (hU : (D.joint M).Preserves U)
    (hword : ∀ v : List RealTest, U (GNS.vector R v) = GNS.vector R (v.map σ))
    (hσ : ∀ (f : RealTest) (x : Point 2), σ f x = r ^ (Δ - 3) * f (r⁻¹ • x))
    (hW : Moments (D.wightman M) 1 (fun x => r⁻¹ • x) (r ^ (Δ - 3))) :
    (D.joint M).Scales U r Δ none ∧
      ∀ i j, (D.joint M).Scales U r 3 (stressLabel i j) := by
  have hd : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  refine ⟨⟨hr, ?_⟩, fun i j => ⟨hr, ?_⟩⟩
  · intro f g hg x y hxy
    rw [D.joint_magnetic, D.joint_magnetic, ← hxy]
    exact magnetic D M U (fun t => r⁻¹ • t) (r ^ (Δ - 3)) σ hU hword hσ f g
      (by simpa only [hd] using hg) x.property
  · intro f g hg x y hxy
    have he : ∀ t, g t = f (r⁻¹ • t) := by
      simpa only [hd, sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul] using hg
    simp only [stressLabel, D.joint_stress, ← hxy]
    exact (tensor D M U 1 (fun t => r⁻¹ • t) (r ^ (Δ - 3)) σ hU hword hσ hW
      f g he x.property i j).trans (identity_action (fun a b => D.stress M a b g (U x.val)) i j)

/-- A physical motion retains the same joint domain, independently of
the marked moment identity. -/
theorem preserves (A : Motion.Action R) : (D.joint M).Preserves A.U :=
  ⟨A.vacuum, fun _ => A.smooth_iff⟩

theorem physical_lorentz (hL : IsProperOrthochronous L)
    (hW : Moments (D.wightman M) L (metricAdjoint L).mulVec 1) :
    (D.joint M).Preserves (Motion.lorentz R hL).U ∧
      (D.joint M).TransformsScalar (Motion.lorentz R hL).U L none ∧
      (D.joint M).TransformsTensor (Motion.lorentz R hL).U L stressLabel := by
  let A := Motion.lorentz R hL
  have hp := preserves D M A
  exact ⟨hp, lorentz D M A.U L A.letter hp A.vector (Motion.lorentz_letter R hL) hW⟩

theorem physical_scale (r : ℝ) (hr : 0 < r)
    (hW : Moments (D.wightman M) 1 (fun x => r⁻¹ • x) (r ^ (Δ - 3))) :
    (D.joint M).Preserves (Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r) ∧
      (D.joint M).Scales (Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r) r Δ none ∧
      ∀ i j, (D.joint M).Scales (Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r)
        r 3 (stressLabel i j) := by
  let A := Motion.dilation h.2.1.reconstruction h.2.2.1.1 hr
  have hp := preserves D M A
  exact ⟨hp, scale D M A.U r A.letter hr hp A.vector
    (Motion.dilation_letter h.2.1.reconstruction h.2.2.1.1 hr) hW⟩

end StressTensor.IsingIII.RealTime.Transport
end
