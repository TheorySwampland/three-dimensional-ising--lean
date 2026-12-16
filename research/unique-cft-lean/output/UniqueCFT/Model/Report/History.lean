module

public import UniqueCFT.Model.Report.Initialization
public import UniqueCFT.Lattice.Report.Radial.Suffix

/-! Restart the physical run at an arbitrary layer. For every fixed
future horizon, the result converges along the full original sequence
of widths approaching a stable observation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Chart

open Filter Set QFTModel.Ising3D Selection
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {n : ℕ}
    {w : Weight} {a : P.menu.A} {i : P.menu.I} {g : Gain P}
    {x : LawProfile} {G V : Set LawProfile} {j : ℕ → ℕ}

structure History (C : Chart P n w a i g V) where
  path : ∀ j, Orbit P (scale C.s n j) n
  start : ∀ j, (path j).state 0 = C.beginState j
  policy : ∀ j k, (path j).gain k = g _ ((path j).state k)
  active : ∀ j, (path j).Prioritizes i

variable {C : Chart P n w a i g V}

theorem history (C : Chart P n w a i g V) {δ : ℝ} (h : P.Ready n δ)
    (hg : ∀ m, ∀ W : Allowed P m, |g m W / W.referenceGain n - 1| ≤ δ) :
    Nonempty C.History := by
  choose O ho h₁ h₂ using fun j => h.prioritize (C.beginState j) g hg i
  exact ⟨⟨O,ho,h₁,h₂⟩⟩

namespace History

variable (R : C.History)

def value (k j : ℕ) := ((R.path j).state k).radial w a

theorem fixed_slot (hs : StableOn (magneticOrbit ν p) G) (hx : x ∈ G) (hv : V ∈ 𝓝 x)
    (hj : Tendsto j atTop atTop) (hy : Tendsto (magneticOrbit ν p ∘ C.grid.time ∘ j) atTop (𝓝 x))
    (k : ℕ) :
    ∀ᶠ l in atTop, (((C.orbit.suffix (j l)).state (k+1)).slot = i ∧
      ((R.path (j l)).state (k+1)).slot = i) := by
  filter_upwards [C.eventual_ahead hs hx hv hj hy (k+1)] with l hl
  have hu := (C.orbit.suffix_slot (j l) (k+1)).trans hl
  refine ⟨hu,R.active (j l) k ?_⟩
  exact Eq.mp (congrArg (P.applicable _) hu) ((C.orbit.suffix (j l)).state (k+1)).applies

theorem advance (hs : StableOn (magneticOrbit ν p) G) (hx : x ∈ G) (hv : V ∈ 𝓝 x)
    (hj : Tendsto j atTop atTop) (hy : Tendsto (magneticOrbit ν p ∘ C.grid.time ∘ j) atTop (𝓝 x))
    (k : ℕ) :
    ∀ᶠ l in atTop, R.value k (j l) ∈ C.block.domain ∧
      C.block.step (R.value k (j l)) = R.value (k+1) (j l) := by
  filter_upwards [R.fixed_slot hs hx hv hj hy k,
    (ChartGrid.stable_ahead C.shift hs hx hj hy (k+1)).eventually hv] with l hl hm
  have h := (R.path (j l)).follows k
  rw [R.policy] at h
  apply C.actual h hl.2
  change magneticOrbit ν p (Real.log (scale (scale C.s n (j l)) n (k+1) : ℝ)) ∈ V
  rw [← Orbit.suffix_width]
  exact hm

set_option synthInstance.maxHeartbeats 100000 in
theorem finite_limit (hs : StableOn (magneticOrbit ν p) G) (hx : x ∈ G) (hv : V ∈ 𝓝 x)
    (hc : x ∈ clusterSet (magneticOrbit ν p)) (k : ℕ) :
    ∃ q ∈ P.states w a, ∀ j : ℕ → ℕ, Tendsto j atTop atTop →
      Tendsto (magneticOrbit ν p ∘ C.grid.time ∘ j) atTop (𝓝 x) →
      Tendsto (R.value k ∘ j) atTop (𝓝 q) := by
  induction k with
  | zero =>
    obtain ⟨q,hq,h⟩ := C.initial_limit hs hx hv hc
    refine ⟨q,hq,fun j hj hy => (h j hj hy).congr fun l => ?_⟩
    rw [Function.comp_apply,value,R.start]
    rfl
  | succ k ih =>
    obtain ⟨q,hq,h⟩ := ih
    have hm : q ∈ C.block.domain := by
      obtain ⟨_,j,hj,hy,_⟩ := C.fiber_nonempty hs hx hc
      exact C.block.compact.isClosed.mem_of_tendsto (h j hj hy)
        ((R.advance hs hx hv hj hy k).mono fun _ hl => hl.1)
    refine ⟨C.block.step q,C.block.target hm,?_⟩
    intro j hj hy
    have he := R.advance hs hx hv hj hy k
    exact ((C.block.uniform.continuousOn q hm).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨h j hj hy,he.mono fun _ hl => hl.1⟩)).congr'
        (he.mono fun _ hl => hl.2)

end History
end UniqueCFT.Report.Radial.Chart
end
