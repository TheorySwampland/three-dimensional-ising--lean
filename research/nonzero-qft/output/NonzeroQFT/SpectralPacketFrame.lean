module

public import NonzeroQFT.SpectralPacketSupport
public import NonzeroQFT.SpectralPacketFrameFourier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Orthonormal transverse and full coordinate frames for the native mirrors. -/

public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory OsterwalderSchraderAxiom

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "L₂" => WithLp 2 (ℝ × E₂)
local notation:max "e" i:arg => (Pi.single i (1 : ℝ) : Point 2)

/-- The coordinate outside a pair of distinct coordinate axes in three dimensions. -/
def packetComplementAxis (i j : Fin 3) (hij : i ≠ j) : Fin 3 :=
  ⟨3 - (i.val + j.val), by
    have h : i.val ≠ j.val := fun h => hij (Fin.ext h)
    omega⟩

theorem packetComplementAxis_ne_left (i j : Fin 3) (hij : i ≠ j) :
    packetComplementAxis i j hij ≠ i := by
  have h : i.val ≠ j.val := fun h => hij (Fin.ext h)
  intro he
  have he' := congrArg Fin.val he
  change 3 - (i.val + j.val) = i.val at he'
  omega

theorem packetComplementAxis_ne_right (i j : Fin 3) (hij : i ≠ j) :
    packetComplementAxis i j hij ≠ j := by
  have h : i.val ≠ j.val := fun h => hij (Fin.ext h)
  intro he
  have he' := congrArg Fin.val he
  change 3 - (i.val + j.val) = j.val at he'
  omega

private def packetTransverseOfPair (u w : Point 2) : E₂ →L[ℝ] Point 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => y 0 • u + y 1 • w
      map_add' := fun y z => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun t y => by simp only [PiLp.smul_apply, smul_add, smul_smul, RingHom.id_apply, smul_eq_mul] }

@[simp] private theorem packetTransverseOfPair_apply (u w : Point 2) (y : E₂) :
    packetTransverseOfPair u w y = y 0 • u + y 1 • w := rfl

/-- The two coordinate axes in the coordinate plane, in increasing order. -/
def coordinatePacketTransverse (i : Fin 3) : E₂ →L[ℝ] Point 2 :=
  packetTransverseOfPair (e (i.succAbove 0)) (e (i.succAbove 1))

theorem coordinatePacketTransverse_apply (i : Fin 3) (y : E₂) :
    coordinatePacketTransverse i y = y 0 • e (i.succAbove 0) + y 1 • e (i.succAbove 1) := by
  rw [coordinatePacketTransverse, packetTransverseOfPair_apply]

@[simp] theorem coordinatePacketTransverse_at_normal (i : Fin 3) (y : E₂) :
    coordinatePacketTransverse i y i = 0 := by
  simp [coordinatePacketTransverse, Ne.symm (Fin.succAbove_ne i 0),
    Ne.symm (Fin.succAbove_ne i 1)]

@[simp] theorem coordinatePacketTransverse_at_axis (i : Fin 3) (y : E₂) (b : Fin 2) :
    coordinatePacketTransverse i y (i.succAbove b) = y b := by
  fin_cases b <;> simp [coordinatePacketTransverse]

private def signedDiagonalPacketTransverse (i j : Fin 3) (hij : i ≠ j) (s : ℝ) :
    E₂ →L[ℝ] Point 2 :=
  packetTransverseOfPair ((Real.sqrt 2)⁻¹ • (e i + s • e j)) (e (packetComplementAxis i j hij))

/-- The transverse coordinates along `(eᵢ + eⱼ) / √2` and the remaining coordinate axis. -/
def diagonalPacketTransverse (i j : Fin 3) (hij : i ≠ j) : E₂ →L[ℝ] Point 2 :=
  signedDiagonalPacketTransverse i j hij 1

/-- The transverse coordinates along `(eᵢ - eⱼ) / √2` and the remaining coordinate axis. -/
def negativeDiagonalPacketTransverse (i j : Fin 3) (hij : i ≠ j) : E₂ →L[ℝ] Point 2 :=
  signedDiagonalPacketTransverse i j hij (-1)

theorem diagonalPacketTransverse_apply (i j : Fin 3) (hij : i ≠ j) (y : E₂) :
    diagonalPacketTransverse i j hij y =
      y 0 • ((Real.sqrt 2)⁻¹ • (e i + e j)) + y 1 • e (packetComplementAxis i j hij) := by
  simp [diagonalPacketTransverse, signedDiagonalPacketTransverse]

theorem negativeDiagonalPacketTransverse_apply (i j : Fin 3) (hij : i ≠ j) (y : E₂) :
    negativeDiagonalPacketTransverse i j hij y =
      y 0 • ((Real.sqrt 2)⁻¹ • (e i - e j)) + y 1 • e (packetComplementAxis i j hij) := by
  simp [negativeDiagonalPacketTransverse, signedDiagonalPacketTransverse, sub_eq_add_neg]

private theorem reflect_coordinate_apply (i k : Fin 3) (x : Point 2) :
    (coordinateFieldMirror i).reflect x k = if k = i then -x k else x k := by
  by_cases hk : k = i <;> simp [coordinateFieldMirror, hk]

private theorem reflect_diagonal_apply (i j : Fin 3) (hij : i ≠ j) (k : Fin 3) (x : Point 2) :
    (diagonalFieldMirror i j hij).reflect x k = x (Equiv.swap i j k) := rfl

theorem coordinatePacketTransverse_reflect (i : Fin 3) (y : E₂) :
    (coordinateFieldMirror i).reflect (coordinatePacketTransverse i y) = coordinatePacketTransverse i y := by
  ext k
  by_cases hk : k = i <;> simp [reflect_coordinate_apply, hk]

theorem diagonalPacketTransverse_reflect (i j : Fin 3) (hij : i ≠ j) (y : E₂) :
    (diagonalFieldMirror i j hij).reflect (diagonalPacketTransverse i j hij y) = diagonalPacketTransverse i j hij y := by
  have hi := packetComplementAxis_ne_left i j hij
  have hj := packetComplementAxis_ne_right i j hij
  ext k
  rw [reflect_diagonal_apply]
  by_cases hki : k = i
  · subst k
    simp [diagonalPacketTransverse_apply, hij, hij.symm, hi.symm, hj.symm]
  by_cases hkj : k = j
  · subst k
    simp [diagonalPacketTransverse_apply, hij, hij.symm, hi.symm, hj.symm]
  rw [Equiv.swap_apply_of_ne_of_ne hki hkj]

theorem negativeDiagonalPacketTransverse_reflect (i j : Fin 3) (hij : i ≠ j) (y : E₂) :
    (negativeDiagonalFieldMirror i j hij).reflect (negativeDiagonalPacketTransverse i j hij y) =
      negativeDiagonalPacketTransverse i j hij y := by
  have hi := packetComplementAxis_ne_left i j hij
  have hj := packetComplementAxis_ne_right i j hij
  ext k
  simp only [negativeDiagonalFieldMirror, ContinuousLinearEquiv.trans_apply, reflect_coordinate_apply,
    reflect_diagonal_apply]
  by_cases hki : k = i
  · subst k
    simp [negativeDiagonalPacketTransverse_apply, hij, hij.symm, hi.symm, hj.symm]
  by_cases hkj : k = j
  · subst k
    simp [negativeDiagonalPacketTransverse_apply, hij, hij.symm, hi.symm, hj.symm]
  simp [hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

private theorem sum_packetAxes (i j : Fin 3) (hij : i ≠ j) (a : Fin 3 → ℝ) :
    ∑ k, a k = a i + a j + a (packetComplementAxis i j hij) := by
  let k := packetComplementAxis i j hij
  have hki : k ≠ i := packetComplementAxis_ne_left i j hij
  have hkj : k ≠ j := packetComplementAxis_ne_right i j hij
  have he : ({i, j, k} : Finset (Fin 3)) = Finset.univ := by
    ext b
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    by_contra! h
    have hv {p q : Fin 3} (h : p ≠ q) : p.val ≠ q.val := fun heq => h (Fin.ext heq)
    have hk : k.val = 3 - (i.val + j.val) := rfl
    have := hv hij
    have := hv hki
    have := hv hkj
    have := hv h.1
    have := hv h.2.1
    have := hv h.2.2
    omega
  rw [← he, Finset.sum_insert (by simp [hij, hki.symm]), Finset.sum_pair hkj.symm]
  ring

private theorem coordinatePacketFrame_norm_sq (i : Fin 3) (t : ℝ) (y : E₂) :
    ‖(WithLp.toLp 2 (t • e i + coordinatePacketTransverse i y) : E₃)‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succAbove _ i]
  simp [Fin.succAbove_ne]

private theorem signedDiagonalPacketFrame_norm_sq (i j : Fin 3) (hij : i ≠ j) (s : ℝ)
    (hs : s ^ 2 = 1) (t : ℝ) (y : E₂) :
    ‖(WithLp.toLp 2 (t • ((Real.sqrt 2)⁻¹ • (e i - s • e j)) +
      signedDiagonalPacketTransverse i j hij s y) : E₃)‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
  have hi := packetComplementAxis_ne_left i j hij
  have hj := packetComplementAxis_ne_right i j hij
  have hsqrt : (Real.sqrt 2)⁻¹ ^ 2 = (1 : ℝ) / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), one_div]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, sum_packetAxes i j hij]
  simp only [signedDiagonalPacketTransverse, packetTransverseOfPair_apply, Fin.sum_univ_two,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  simp only [hij, hij.symm, hi, hj, hi.symm, hj.symm, ↓reduceIte, mul_zero, mul_one,
    add_zero, zero_add, sub_zero, zero_sub]
  calc
    _ = ((Real.sqrt 2)⁻¹ ^ 2) * ((t + y 0) ^ 2 + s ^ 2 * (y 0 - t) ^ 2) + (y 1) ^ 2 := by ring
    _ = _ := by rw [hsqrt, hs]; ring

private def packetFrameTail (z : E₃) : E₂ := WithLp.toLp 2 (fun i : Fin 2 => z i.succ)

private def packetFrameLinear (v : Point 2) (T : E₂ →L[ℝ] Point 2) : E₃ →ₗ[ℝ] E₃ where
  toFun z := WithLp.toLp 2 (z 0 • v + T (packetFrameTail z))
  map_add' z w := by
    have h : packetFrameTail (z + w) = packetFrameTail z + packetFrameTail w := by ext i; rfl
    rw [h, map_add, PiLp.add_apply, add_smul, ← WithLp.toLp_add]
    congr 1
    abel
  map_smul' t z := by
    have h : packetFrameTail (t • z) = t • packetFrameTail z := by ext i; rfl
    rw [h, map_smul, PiLp.smul_apply, ← WithLp.toLp_smul, smul_add, smul_smul, RingHom.id_apply, smul_eq_mul]

private def packetFrameOfSplit (v : Point 2) (T : E₂ →L[ℝ] Point 2)
    (hsplit : ∀ (t : ℝ) (y : E₂), ‖(WithLp.toLp 2 (t • v + T y) : E₃)‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2) :
    E₃ ≃ₗᵢ[ℝ] E₃ := by
  let L := packetFrameLinear v T
  have hnorm (z : E₃) : ‖L z‖ = ‖z‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖(WithLp.toLp 2 (z 0 • v + T (packetFrameTail z)) : E₃)‖ ^ 2 = ‖z‖ ^ 2
    rw [hsplit, EuclideanSpace.real_norm_sq_eq (packetFrameTail z), EuclideanSpace.real_norm_sq_eq z,
      Fin.sum_univ_three, Fin.sum_univ_two]
    change z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2) = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2
    ring
  have hI : Function.Injective L := ({ toLinearMap := L, norm_map' := hnorm } : E₃ →ₗᵢ[ℝ] E₃).injective
  exact { LinearEquiv.ofBijective L ⟨hI, LinearMap.injective_iff_surjective.mp hI⟩ with
    norm_map' := hnorm }

private theorem packetFrameOfSplit_apply (v : Point 2) (T : E₂ →L[ℝ] Point 2)
    (hsplit : ∀ (t : ℝ) (y : E₂), ‖(WithLp.toLp 2 (t • v + T y) : E₃)‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2)
    (z : E₃) :
    packetFrameOfSplit v T hsplit z = WithLp.toLp 2 (z 0 • v + T (packetFrameTail z)) := rfl

/-- The full orthonormal coordinate frame, with the normal as its first vector. -/
def coordinatePacketFrame (i : Fin 3) : E₃ ≃ₗᵢ[ℝ] E₃ :=
  packetFrameOfSplit (e i) (coordinatePacketTransverse i) (coordinatePacketFrame_norm_sq i)

/-- The full orthonormal frame with first vector `(eᵢ - eⱼ) / √2`. -/
def diagonalPacketFrame (i j : Fin 3) (hij : i ≠ j) : E₃ ≃ₗᵢ[ℝ] E₃ :=
  packetFrameOfSplit ((Real.sqrt 2)⁻¹ • (e i - e j)) (diagonalPacketTransverse i j hij)
    (fun t y => by simpa [diagonalPacketTransverse] using
      signedDiagonalPacketFrame_norm_sq i j hij 1 (by norm_num) t y)

/-- The full orthonormal frame with first vector `(eᵢ + eⱼ) / √2`. -/
def negativeDiagonalPacketFrame (i j : Fin 3) (hij : i ≠ j) : E₃ ≃ₗᵢ[ℝ] E₃ :=
  packetFrameOfSplit ((Real.sqrt 2)⁻¹ • (e i + e j)) (negativeDiagonalPacketTransverse i j hij)
    (fun t y => by simpa [negativeDiagonalPacketTransverse, sub_eq_add_neg] using
      signedDiagonalPacketFrame_norm_sq i j hij (-1) (by norm_num) t y)

theorem coordinatePacketFrame_apply (i : Fin 3) (z : E₃) :
    coordinatePacketFrame i z =
      WithLp.toLp 2 (z 0 • e i + coordinatePacketTransverse i (WithLp.toLp 2 (fun b : Fin 2 => z b.succ))) := by
  rw [coordinatePacketFrame, packetFrameOfSplit_apply, packetFrameTail]

theorem diagonalPacketFrame_apply (i j : Fin 3) (hij : i ≠ j) (z : E₃) :
    diagonalPacketFrame i j hij z = WithLp.toLp 2
      (z 0 • ((Real.sqrt 2)⁻¹ • (e i - e j)) +
        diagonalPacketTransverse i j hij (WithLp.toLp 2 (fun b : Fin 2 => z b.succ))) := by
  rw [diagonalPacketFrame, packetFrameOfSplit_apply, packetFrameTail]

theorem negativeDiagonalPacketFrame_apply (i j : Fin 3) (hij : i ≠ j) (z : E₃) :
    negativeDiagonalPacketFrame i j hij z = WithLp.toLp 2
      (z 0 • ((Real.sqrt 2)⁻¹ • (e i + e j)) +
        negativeDiagonalPacketTransverse i j hij (WithLp.toLp 2 (fun b : Fin 2 => z b.succ))) := by
  rw [negativeDiagonalPacketFrame, packetFrameOfSplit_apply, packetFrameTail]

private theorem transverse_norm_of_split (v : Point 2) (T : E₂ →L[ℝ] Point 2)
    (hsplit : ∀ (t : ℝ) (y : E₂), ‖(WithLp.toLp 2 (t • v + T y) : E₃)‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2)
    (y : E₂) : ‖(WithLp.toLp 2 (T y) : E₃)‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simpa using hsplit 0 y

theorem coordinatePacketTransverse_norm (i : Fin 3) (y : E₂) :
    ‖(WithLp.toLp 2 (coordinatePacketTransverse i y) : E₃)‖ = ‖y‖ :=
  transverse_norm_of_split _ _ (coordinatePacketFrame_norm_sq i) y

theorem diagonalPacketTransverse_norm (i j : Fin 3) (hij : i ≠ j) (y : E₂) :
    ‖(WithLp.toLp 2 (diagonalPacketTransverse i j hij y) : E₃)‖ = ‖y‖ :=
  transverse_norm_of_split (v := (Real.sqrt 2)⁻¹ • (e i - e j)) _
    (fun t y => by simpa [diagonalPacketTransverse] using
      signedDiagonalPacketFrame_norm_sq i j hij 1 (by norm_num) t y) y

theorem negativeDiagonalPacketTransverse_norm (i j : Fin 3) (hij : i ≠ j) (y : E₂) :
    ‖(WithLp.toLp 2 (negativeDiagonalPacketTransverse i j hij y) : E₃)‖ = ‖y‖ :=
  transverse_norm_of_split (v := (Real.sqrt 2)⁻¹ • (e i + e j)) _
    (fun t y => by simpa [negativeDiagonalPacketTransverse, sub_eq_add_neg] using
      signedDiagonalPacketFrame_norm_sq i j hij (-1) (by norm_num) t y) y

private theorem range_packetTransverseOfSplit {m : FieldMirror} {v : Point 2} (hv : PacketNormal m v)
    (T : E₂ →L[ℝ] Point 2) (hT : ∀ y, m.reflect (T y) = T y) (F : E₃ ≃ₗᵢ[ℝ] E₃)
    (hF : ∀ z : E₃, F z = WithLp.toLp 2 (z 0 • v + T (packetFrameTail z))) :
    Set.range T = {x | m.reflect x = x} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact hT y
  · intro hx
    obtain ⟨z, hz⟩ := F.surjective (WithLp.toLp 2 x)
    rw [hF] at hz
    have hzx : z 0 • v + T (packetFrameTail z) = x := congrArg (WithLp.ofLp (p := 2)) hz
    have hl := congrArg m.level hzx
    rw [hv.level_add, hv.level_smul, hv.level_eq_zero_of_fixed (hT _), add_zero,
      hv.level_eq_zero_of_fixed (show m.reflect x = x from hx)] at hl
    have ht : z 0 = 0 := (mul_eq_zero.mp hl).resolve_right hv.positive.ne'
    exact ⟨packetFrameTail z, by simpa [ht] using hzx⟩

theorem coordinatePacketTransverse_range (i : Fin 3) :
    Set.range (coordinatePacketTransverse i) = {x | (coordinateFieldMirror i).reflect x = x} :=
  range_packetTransverseOfSplit (coordinate_packetNormal i) _ (coordinatePacketTransverse_reflect i)
    (coordinatePacketFrame i) (coordinatePacketFrame_apply i)

theorem diagonalPacketTransverse_range (i j : Fin 3) (hij : i ≠ j) :
    Set.range (diagonalPacketTransverse i j hij) = {x | (diagonalFieldMirror i j hij).reflect x = x} :=
  range_packetTransverseOfSplit (diagonal_packetNormal i j hij) _ (diagonalPacketTransverse_reflect i j hij)
    (diagonalPacketFrame i j hij) (diagonalPacketFrame_apply i j hij)

theorem negativeDiagonalPacketTransverse_range (i j : Fin 3) (hij : i ≠ j) :
    Set.range (negativeDiagonalPacketTransverse i j hij) = {x | (negativeDiagonalFieldMirror i j hij).reflect x = x} :=
  range_packetTransverseOfSplit (negativeDiagonal_packetNormal i j hij) _
    (negativeDiagonalPacketTransverse_reflect i j hij) (negativeDiagonalPacketFrame i j hij)
    (negativeDiagonalPacketFrame_apply i j hij)

/-- Product coordinates for the frame normal to a coordinate plane. -/
def coordinatePacketProductFrame (i : Fin 3) : L₂ ≃ₗᵢ[ℝ] E₃ :=
  NonzeroQFT.packetFrameCoordinates.trans (coordinatePacketFrame i)

/-- Product coordinates with first axis `(eᵢ - eⱼ) / √2`. -/
def diagonalPacketProductFrame (i j : Fin 3) (hij : i ≠ j) : L₂ ≃ₗᵢ[ℝ] E₃ :=
  NonzeroQFT.packetFrameCoordinates.trans (diagonalPacketFrame i j hij)

/-- Product coordinates with first axis `(eᵢ + eⱼ) / √2`. -/
def negativeDiagonalPacketProductFrame (i j : Fin 3) (hij : i ≠ j) : L₂ ≃ₗᵢ[ℝ] E₃ :=
  NonzeroQFT.packetFrameCoordinates.trans (negativeDiagonalPacketFrame i j hij)

theorem coordinatePacketProductFrame_apply (i : Fin 3) (t : ℝ) (y : E₂) :
    (coordinatePacketProductFrame i (WithLp.toLp 2 (t, y))).ofLp =
      t • e i + coordinatePacketTransverse i y := by
  unfold coordinatePacketProductFrame
  rw [LinearIsometryEquiv.trans_apply, coordinatePacketFrame_apply]
  simp only [NonzeroQFT.packetFrameCoordinates_apply_zero,
    NonzeroQFT.packetFrameCoordinates_apply_succ, WithLp.toLp_ofLp]

theorem diagonalPacketProductFrame_apply (i j : Fin 3) (hij : i ≠ j) (t : ℝ) (y : E₂) :
    (diagonalPacketProductFrame i j hij (WithLp.toLp 2 (t, y))).ofLp =
      t • ((Real.sqrt 2)⁻¹ • (e i - e j)) + diagonalPacketTransverse i j hij y := by
  unfold diagonalPacketProductFrame
  rw [LinearIsometryEquiv.trans_apply, diagonalPacketFrame_apply]
  simp only [NonzeroQFT.packetFrameCoordinates_apply_zero,
    NonzeroQFT.packetFrameCoordinates_apply_succ, WithLp.toLp_ofLp]

theorem negativeDiagonalPacketProductFrame_apply (i j : Fin 3) (hij : i ≠ j) (t : ℝ) (y : E₂) :
    (negativeDiagonalPacketProductFrame i j hij (WithLp.toLp 2 (t, y))).ofLp =
      t • ((Real.sqrt 2)⁻¹ • (e i + e j)) + negativeDiagonalPacketTransverse i j hij y := by
  unfold negativeDiagonalPacketProductFrame
  rw [LinearIsometryEquiv.trans_apply, negativeDiagonalPacketFrame_apply]
  simp only [NonzeroQFT.packetFrameCoordinates_apply_zero,
    NonzeroQFT.packetFrameCoordinates_apply_succ, WithLp.toLp_ofLp]

/-- The two diagonal charts exchange their first two axes and keep the third one. -/
theorem negativeDiagonalPacketProductFrame_swap_diagonal (i j : Fin 3) (hij : i ≠ j)
    (q₁ q₂ r : ℝ) :
    negativeDiagonalPacketProductFrame i j hij (WithLp.toLp 2 (q₁, (WithLp.toLp 2 ![q₂, r] : E₂))) =
      diagonalPacketProductFrame i j hij (WithLp.toLp 2 (q₂, (WithLp.toLp 2 ![q₁, r] : E₂))) := by
  apply WithLp.ofLp_injective
  rw [negativeDiagonalPacketProductFrame_apply, diagonalPacketProductFrame_apply,
    negativeDiagonalPacketTransverse_apply, diagonalPacketTransverse_apply]
  change q₁ • ((Real.sqrt 2)⁻¹ • (e i + e j)) +
      (q₂ • ((Real.sqrt 2)⁻¹ • (e i - e j)) + r • e (packetComplementAxis i j hij)) =
    q₂ • ((Real.sqrt 2)⁻¹ • (e i - e j)) +
      (q₁ • ((Real.sqrt 2)⁻¹ • (e i + e j)) + r • e (packetComplementAxis i j hij))
  abel

/-- The two diagonal Fourier integrals agree at frequencies describing the same
Euclidean momentum in their respective charts. -/
theorem negativeDiagonalPacketProductFrame_fourier_eq_diagonal (i j : Fin 3) (hij : i ≠ j)
    (g : Point 2 → ℂ) (q₁ q₂ r : ℝ) :
    let p₁ : E₂ := WithLp.toLp 2 ![q₁, r]
    let p₂ : E₂ := WithLp.toLp 2 ![q₂, r]
    (∫ x : ℝ × E₂, Complex.exp ((-(q₁ * x.1 + inner ℝ p₂ x.2) : ℝ) * Complex.I) *
      g ((negativeDiagonalPacketProductFrame i j hij) (WithLp.toLp 2 x)).ofLp) =
    (∫ x : ℝ × E₂, Complex.exp ((-(q₂ * x.1 + inner ℝ p₁ x.2) : ℝ) * Complex.I) *
      g ((diagonalPacketProductFrame i j hij) (WithLp.toLp 2 x)).ofLp) := by
  dsimp only
  rw [NonzeroQFT.spectralPacketFrame_fourier_point, NonzeroQFT.spectralPacketFrame_fourier_point,
    negativeDiagonalPacketProductFrame_swap_diagonal]

/-- A diagonal change of time axis sends the selected momentum and the old time
coordinate to their normalized sum and difference. -/
theorem negativeDiagonalPacketProductFrame_to_coordinate (j : Fin 3) (s : Fin 2) (q : ℝ) (w : E₂) :
    let i := j.succAbove s
    let p := w s
    let r := w (if s = 0 then 1 else 0)
    negativeDiagonalPacketProductFrame i j (Fin.succAbove_ne j s)
      (WithLp.toLp 2 ((Real.sqrt 2)⁻¹ * (p + q),
        (WithLp.toLp 2 ![(Real.sqrt 2)⁻¹ * (p - q), r] : E₂))) =
      coordinatePacketProductFrame j (WithLp.toLp 2 (q, w)) := by
  dsimp only
  let i := j.succAbove s
  let hij : i ≠ j := Fin.succAbove_ne j s
  let k := packetComplementAxis i j hij
  let b := if s = 0 then (1 : Fin 2) else 0
  have hki : k ≠ i := packetComplementAxis_ne_left i j hij
  have hkj : k ≠ j := packetComplementAxis_ne_right i j hij
  have hk : j.succAbove b = k := by
    obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hkj
    have hus : u ≠ s := fun heq => hki (hu.symm.trans (congrArg j.succAbove heq))
    have hub : u = b := by
      fin_cases u <;> fin_cases s <;> simp_all [b]
    exact hub ▸ hu
  have hw : coordinatePacketTransverse j w = w s • e i + w b • e k := by
    rw [coordinatePacketTransverse_apply, ← hk]
    fin_cases s
    · simp [i, b]
    · simp [i, b, add_comm]
  apply WithLp.ofLp_injective
  rw [negativeDiagonalPacketProductFrame_apply, coordinatePacketProductFrame_apply,
    negativeDiagonalPacketTransverse_apply, hw]
  have hsq : (Real.sqrt 2)⁻¹ ^ 2 = (1 : ℝ) / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), one_div]
  change ((Real.sqrt 2)⁻¹ * (w s + q)) • ((Real.sqrt 2)⁻¹ • (e i + e j)) +
      (((Real.sqrt 2)⁻¹ * (w s - q)) • ((Real.sqrt 2)⁻¹ • (e i - e j)) + w b • e k) =
    q • e j + (w s • e i + w b • e k)
  ext a
  by_cases hai : a = i
  · subst a
    simp [hij, hki.symm]
    linear_combination (2 * w s) * hsq
  by_cases haj : a = j
  · subst a
    simp [hij.symm, hkj.symm]
    linear_combination (2 * q) * hsq
  simp [Pi.single_apply, hai, haj]

theorem negativeDiagonalPacketProductFrame_to_coordinate_01 (q p r : ℝ) :
    negativeDiagonalPacketProductFrame 1 0 (by decide)
      (WithLp.toLp 2 ((Real.sqrt 2)⁻¹ * (p + q),
        (WithLp.toLp 2 ![(Real.sqrt 2)⁻¹ * (p - q), r] : E₂))) =
      coordinatePacketProductFrame 0 (WithLp.toLp 2 (q, (WithLp.toLp 2 ![p, r] : E₂))) :=
  negativeDiagonalPacketProductFrame_to_coordinate 0 0 q (WithLp.toLp 2 ![p, r])

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
