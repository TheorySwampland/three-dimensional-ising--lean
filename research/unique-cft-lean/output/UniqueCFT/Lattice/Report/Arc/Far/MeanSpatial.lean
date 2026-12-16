module

public import UniqueCFT.Lattice.Report.Arc.Far.Vacuum
public import UniqueCFT.Lattice.Report.Arc.Far.Spatial

/-! A centered even density is paired only with the centered even
part of the other reading. Each leg is above energy one. Their
product gives both boundary estimates at the vacuum level. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Radial Resampling
open scoped TensorProduct Classical

variable {B Y : Type} [CommRing B] [Algebra ℝ B]
    {φ ψ : Y → Y} {V : Local B Y} {ℓ : Local B Y →ₗ[B] B}

variable [FiniteDimensional ℝ B] [Fintype Y] {b : Null.Base B} {w : Weight} {a : Y}
    {q : B ⊗[ℝ] Space Y} {R : Module.End B (Local B Y)}

private theorem center_pair (h : StationaryLaw b w a q R φ ψ ℓ) (hφ : Function.Involutive φ)
    (hv : ℓ V = 0) (heven : (tableSpin φ).baseChange B V = V) (J : Local B Y) :
    ∃ Z : Local B Y, (tableSpin φ).baseChange B Z = Z ∧ ℓ Z = 0 ∧
      ∀ z : Site, ℓ (prod B Y Z (shiftA B Y z V)) = ℓ (prod B Y J (shiftA B Y z V)) := by
  let A := half B • (J + (tableSpin φ).baseChange B J)
  have ha : (tableSpin φ).baseChange B A = A := by
    unfold A
    rw [map_smul,map_add,spin_twice hφ,add_comm]
  refine ⟨A - ℓ A • unit B Y,?_,?_,?_⟩
  · rw [map_sub,ha,map_smul,spin_unit]
  · rw [map_sub,map_smul ℓ (ℓ A) (unit B Y),h.unit,smul_eq_mul,mul_one,sub_self]
  intro z
  let W := shiftA B Y z V
  have hu : prod B Y (unit B Y) W = W :=
    eval_ext fun x => by rw [eval_prod,eval_unit,one_mul]
  have hs : prod B Y ((tableSpin φ).baseChange B J) W =
      (tableSpin φ).baseChange B (prod B Y J W) := by
    have hw : (tableSpin φ).baseChange B W = W := by
      unfold W
      rw [spin_shift,heven]
    apply eval_ext
    intro x
    rw [eval_flip,eval_prod,eval_prod,eval_flip,←eval_flip φ W,hw]
  have he : ℓ W = 0 := (h.shift z V).trans hv
  have hh : half B + half B = 1 := by
    rw [half,←map_add,show (1:ℝ)/2+1/2=1 by norm_num,map_one]
  change ℓ (prod B Y (A-ℓ A • unit B Y) W) = _
  rw [map_sub,LinearMap.sub_apply,map_smul (prod B Y) (ℓ A) (unit B Y),LinearMap.smul_apply,hu,
    map_sub,map_smul ℓ (ℓ A) W,he,smul_zero,sub_zero]
  unfold A
  rw [map_smul (prod B Y),LinearMap.smul_apply,map_add,LinearMap.add_apply,hs,
    map_smul,map_add,h.spin,smul_add,←add_smul,hh,one_smul]

variable {E : ℝ → Type} [∀ e, AddCommGroup (E e)] [∀ e, Module B (E e)]
    {U : ∀ e, Local B Y →ₗ[B] E e} {M : ∀ e, E e →ₗ[B] Local B Y}

theorem Spectrum.spatialMean (h : Spectrum b w a q U M)
    (hℓ : StationaryLaw b w a q R φ ψ ℓ) (hφ : Function.Involutive φ)
    (hq : RegularEnergy w a q) {n : ℕ} (hn : 2 ≤ n)
    (hz : ∀ Z, (tableSpin φ).baseChange B Z = Z → ℓ Z = 0 → ∀ e ≤ 1, U e Z = 0)
    (hp : ∀ (l : B →ₗ[ℝ] ℝ), ∀ e > 1, ∀ d ≥ 1, ∀ x y,
      Beyond 2 (fun z : Site => l (ℓ (prod B Y (M e x) (shiftA B Y z (M d y))))))
    (J : Local B Y) : SpatialBound n (meanToMark ℓ) J ℓ φ ψ := by
  intro l V hv heven
  obtain ⟨Z,hZ,h₀,he⟩ := center_pair hℓ hφ hv heven J
  have hm : ∀ F ∈ extended b w a q, meanToMark ℓ F = 0 := by
    intro F hF
    simp [meanToMark,hℓ.kill F hF]
  let m := l.comp ((TensorProduct.AlgebraTensorModule.rid ℝ B B).symm.toLinearMap.restrictScalars ℝ)
  have hs : Beyond 2 (sample (meanToMark ℓ) l Z V) :=
    h.double hℓ.meanContinuous.scalar hm hq l (hz Z hZ h₀) (t := 1)
      (fun d hd => hz V heven hv d hd.le) (hp m)
  have he' : sample (meanToMark ℓ) l Z V = sample (meanToMark ℓ) l J V :=
    funext fun z => congrArg m (he z)
  rw [he'] at hs
  have ht : Beyond 1 (sample (meanToMark ℓ) l J V) := by
    obtain ⟨s,hs,hh⟩ := hs
    exact ⟨s,lt_trans one_lt_two hs,hh⟩
  exact ⟨Beyond.band (by simpa only [Nat.cast_one] using ht) hn,
    fun _ => Beyond.band (by simpa only [Nat.cast_ofNat] using hs) hn⟩

end UniqueCFT.Report.Arc.Far
end
