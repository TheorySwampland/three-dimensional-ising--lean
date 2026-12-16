module

public import UniqueCFT.Model.Report.Spatial.Restrict
public import UniqueCFT.Model.Report.StrongObserve

/-! The physical germ on the cubic sector. Both the actual transfer
and the compact operator used to extract its center act on this
invariant domain. No extraneous anisotropic modes enter the center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open QFTModel.Ising3D Filter Spatial Selection Rigidity
open scoped Topology Classical

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g V}

structure CubeChart (D : Step P n w a) (C : Chart P n w a D.slot g V)
    (x : LawProfile) where
  state : Physical D C x
  spectral : state.Spectral
  action : MenuAction Cube.action P.menu
  chart : JetChart D (C.asBlock state.active) state.code
  buffer : Projection.Buffer P D.slot n
  layers : D.Layers state.code
  germ : Germ (chart.restrict action) (chart.base action (spectral.mem_plane chart action))

namespace CubeChart

variable (L : CubeChart D C x)

theorem input : L.state.code ∈ D.inputs := L.state.sound.encoded_input L.state.eligible

theorem mem : L.chart.x ∈ L.chart.plane L.action :=
  L.spectral.mem_plane L.chart L.action

theorem analytic : AnalyticAt ℝ (L.chart.restrict L.action) (L.chart.base L.action L.mem) :=
  L.chart.restrict_analytic L.action L.mem L.input L.spectral.odd

def direction : L.germ.Base →L[ℝ] Space P.menu.A :=
  (L.chart.includePlane L.action).comp L.germ.Base.subtypeL

theorem direction_injective : Function.Injective L.direction :=
  fun _ _ h => Subtype.ext (L.chart.includePlane_injective L.action h)

theorem admissible (v : L.germ.Base) : Admissible L.action w a (L.direction v) :=
  L.chart.admissible L.action v.val

theorem fixed_direction (v : L.germ.Base) :
    D.evenDerivative L.state.code (L.direction v) = L.direction v := by
  change D.evenDerivative _ (L.chart.includePlane L.action v.val) = _
  rw [← L.chart.restrict_commute L.action L.mem L.input L.spectral.odd,
    L.germ.derivative.hasFDerivAt.fderiv]
  have hv : L.germ.A v.val = v.val :=
    (congrArg L.germ.A (L.germ.center_base v).symm).trans
      ((L.germ.split.fixed v).trans (L.germ.center_base v))
  rw [hv]
  rfl

def observation : L.germ.Base →L[ℝ] Projection.Target L.state.fixed w a :=
  (Projection.observe L.state.fixed w a).comp L.direction

theorem injective : Function.Injective L.observation := by
  intro u v he
  apply sub_eq_zero.mp
  apply L.direction_injective
  rw [map_zero]
  have hz : Projection.observe L.state.fixed w a (L.direction (u-v)) = 0 :=
    (map_sub L.observation _ _).trans (sub_eq_zero.mpr he)
  have ht := L.state.decay L.spectral.transfer L.spectral.contract _ hz
  have hp (j : ℕ) : (D.evenDerivative L.state.code ^ j) (L.direction (u-v)) =
      L.direction (u-v) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,L.fixed_direction]
  simp only [hp] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

theorem exists_of_chart (R : Physical D C x) (hs : R.Spectral)
    (G : MenuAction Cube.action P.menu) (M : JetChart D (C.asBlock R.active) R.code)
    (hb : Projection.Buffer P D.slot n) (hl : D.Layers R.code) :
    ∃ L : CubeChart D C x, L.action = G := by
  have hu : R.code ∈ D.inputs := R.sound.encoded_input R.eligible
  have hm := hs.mem_plane M G
  have ha := M.restrict_analytic G hm hu hs.odd
  have hc := M.restrict_compact G hm hu hs.odd
  have h₀ (y : M.plane G) (hy : M.includePlane G y = 0) :
      Tendsto (fun j : ℕ => (fderiv ℝ (M.restrict G) (M.base G hm) ^ j) y)
        atTop (𝓝 0) := by
    have he : y = 0 := M.includePlane_injective G (hy.trans (map_zero _).symm)
    simp only [he,map_zero]
    exact tendsto_const_nhds
  obtain ⟨S⟩ := R.sound.strong_spectral R.eligible R.fixed R.stationary hs.odd C.ratio
    hb hs.transfer hl hs.contract hc (M.restrict_commute G hm hu hs.odd) h₀
  have hf : M.restrict G (M.base G hm) = M.base G hm :=
    Subtype.ext ((M.restrict_eq G hm hu hs.odd).eq_of_nhds.trans
      (M.toAnalyticChart.fixed R.mem R.fixed_code))
  let N : Germ (M.restrict G) (M.base G hm) :=
    ⟨_,S,hf,hc,(ha.contDiffAt (n := 1)).hasStrictFDerivAt_fderiv one_ne_zero⟩
  exact ⟨⟨R,hs,G,M,hb,hl,N⟩,rfl⟩

end CubeChart
end UniqueCFT.Report.Radial
end
