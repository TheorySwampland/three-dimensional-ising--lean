module

public import UniqueCFT.Lattice.Report.Arc.Far.Coordinates
public import UniqueCFT.Lattice.Report.Arc.Far.Spectrum
public import UniqueCFT.Lattice.Report.Arc.Far.Table

/-! The original pair with a general insertion differs from the
continuous three-slot principal Rigidity.Profile.kernel (V := V →L[ℝ] W →L[ℝ] Z) by a summable power, including
after fixed linear inclusions and projections. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D (Site)
open Null Radial Resampling Rigidity.Profile
open UniqueCFT.Report.Profile (table)
open scoped TensorProduct Classical

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {V W Z X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {A : V ≃L[ℝ] V} {G : W ≃L[ℝ] W} {F : Z ≃L[ℝ] Z}
    {n p : ℕ} {r e : ℝ}
    {B H Y : Type} [CommRing B] [Algebra ℝ B] [AddCommGroup H] [Module ℝ H]
    {L : Local B Y →ₗ[B] Mark B H} {D : Mark B H ≃ₗ[ℝ] Z}
    {J : V →ₗ[ℝ] Local B Y}
    {E : ℝ → Type} [∀ e, AddCommGroup (E e)] [∀ e, Module B (E e)]
    [∀ e, Module ℝ (E e)] [∀ e, IsScalarTower ℝ B (E e)]
    {U : ∀ e, Local B Y →ₗ[B] E e} {M : ∀ e, E e →ₗ[B] Local B Y}

theorem higher (T : W ≃ₗ[ℝ] E e)
    (hs : Scheme (V := V →L[ℝ] W →L[ℝ] Z) n (Rigidity.Profile.radial (Fin 3)) (coupling A G F)
      (table L D.toLinearMap J (((M e).restrictScalars ℝ).comp T.toLinearMap)))
    (ha : PowerEstimate n p 3 A) (he : PowerEstimate n p e G) (hf : PowerEstimate n p 3 F)
    (hr : 0 ≤ r) (hm : r < e) (v : V) (l : Mark B H →ₗ[ℝ] ℝ) (y : E e) :
    Beyond r (sample L l (J v) (M e y)) := by
  have hh := table_beyond hs ha he hf hr (by linarith only [hm])
    v (T.symm y) (l.comp D.symm.toLinearMap)
  have hl : (l.comp D.symm.toLinearMap).comp D.toLinearMap = l := by
    apply LinearMap.ext
    intro x
    exact congrArg l (D.symm_apply_apply x)
  rw [hl,LinearMap.comp_apply,LinearEquiv.coe_coe,T.apply_symm_apply] at hh
  exact hh

variable [FiniteDimensional ℝ B] [Fintype Y] {b : Null.Base B} {w : Weight} {a : Y}
    {q : B ⊗[ℝ] Space Y} {Z₀ : Local B Y}

theorem Spectrum.ward (h : Spectrum b w a q U M)
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ H ∈ extended b w a q, L H = 0) (hq : RegularEnergy w a q)
    (hv : ∀ e < 3, U e Z₀ = 0)
    (hh : ∀ v l, ∀ e > 3, ∀ x, Beyond 3 (sample L l (J v) (M e x)))
    (T : W ≃ₗ[ℝ] E 3)
    (hs : Scheme (V := V →L[ℝ] W →L[ℝ] Z) n (Rigidity.Profile.radial (Fin 3)) (coupling A G F)
      (table L D.toLinearMap J (((M 3).restrictScalars ℝ).comp T.toLinearMap)))
    (i : X →L[ℝ] V) (p : Z →L[ℝ] X)
    (f : Site → X →L[ℝ] X)
    (hf : ∀ z x, f z x = p (D (pairAt L (J (i x)) Z₀ z))) :
    let K := Rigidity.Profile.kernel (V := V →L[ℝ] W →L[ℝ] Z) n (coupling A G F)
      (table L D.toLinearMap J (((M 3).restrictScalars ℝ).comp T.toLinearMap))
    let g := fun z => p.comp (((K z).flip (T.symm (U 3 Z₀))).comp i)
    ∃ c > (0:ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Site, 1 < ‖realPoint z‖ →
      ‖f z - g (realPoint z)‖ ≤ C/‖realPoint z‖^(3+c) := by
  intro K g
  apply Beyond.ward (f := fun z => f z - g (realPoint z))
  apply Beyond.operator
  intro x l
  let l' := l.comp p.toLinearMap
  have ht := table_error hs 3 (i x) (T.symm (U 3 Z₀)) l'
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,T.apply_symm_apply] at ht
  have he := h.principal hL hz hq (l'.comp D.toLinearMap) hv (hh (i x) _) ht
  simp only [_root_.sub_apply,hf,map_sub]
  exact he

end UniqueCFT.Report.Arc.Far
end
