module

public import UniqueCFT.Analysis.CompactGraph
public import UniqueCFT.Lattice.Report.Radial.Limit
public import UniqueCFT.Lattice.Report.Speed.Moving

/-! The coarse-graining map on the compact closure of the actual
admissible inputs for a fixed slot. A sample is an exact transition
between physical instruments at widths s and sn. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open Filter QFTModel.Ising3D
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {n s : ℕ}
    {w : Weight} {a : P.menu.A} {i : P.menu.I}

abbrev Gain (P : Protocol ν p) := ∀ s, Allowed P s → ℝ

def Samples (P : Protocol ν p) (n : ℕ) (w : Weight) (a : P.menu.A)
    (i : P.menu.I) (g : Gain P) : Set (Space P.menu.A × Space P.menu.A) :=
  {z | ∃ (s : ℕ) (W : Allowed P s) (Y : Allowed P (s*n)) (hn : 0 < n),
    W.Follows Y hn (g s W) ∧ Y.slot = i ∧ z = (W.radial w a,Y.radial w a)}

/-- A map is determined only on the indicated compact domain. The
codomain is the full compact set of admissible states. -/
structure BlockMap (P : Protocol ν p) (n : ℕ) (w : Weight) (a : P.menu.A)
    (i : P.menu.I) (g : Gain P) where
  domain : Set (Space P.menu.A)
  step : Space P.menu.A → Space P.menu.A
  compact : IsCompact domain
  source : domain ⊆ P.states w a
  target : Set.MapsTo step domain (P.states w a)
  uniform : UniformContinuousOn step domain
  graph : ∀ x y, (x,y) ∈ closure (Samples P n w a i g) ↔ x ∈ domain ∧ step x = y

def UpdateControl (P : Protocol ν p) (n : ℕ) (i : P.menu.I) (g : Gain P) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ {s t : ℕ} {W : Allowed P s} {U : Allowed P t}
      {Y : Allowed P (s*n)} {Z : Allowed P (t*n)} {hn : 0 < n} {a : P.menu.A},
    W.Follows Y hn (g s W) → U.Follows Z hn (g t U) →
    Y.slot = i → Z.slot = i → (∀ x, dist (W.q a x) (U.q a x) ≤ δ) →
    ∀ c x, dist (Y.q c x) (Z.q c x) < ε

variable {g : Gain P}

theorem BlockMap.actual (B : BlockMap P n w a i g) {W : Allowed P s} {Y : Allowed P (s*n)}
    {hn : 0 < n} (h : W.Follows Y hn (g s W)) (hi : Y.slot = i) :
    W.radial w a ∈ B.domain ∧ B.step (W.radial w a) = Y.radial w a :=
  (B.graph _ _).mp (subset_closure ⟨s,W,Y,hn,h,hi,rfl⟩)

theorem UpdateControl.blockMap (h : UpdateControl P n i g) (w : Weight) (a : P.menu.A) :
    Nonempty (BlockMap P n w a i g) := by
  have hG : Samples P n w a i g ⊆ P.states w a ×ˢ P.states w a := by
    rintro _ ⟨_,W,Y,_,_,_,rfl⟩
    exact ⟨W.mem_states w a,Y.mem_states w a⟩
  have hu (x : Site → P.menu.A) (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > (0:ℝ), ∀ u ∈ Samples P n w a i g, ∀ v ∈ Samples P n w a i g,
        dist u.1 v.1 < δ → dist (read w x u.2) (read w x v.2) < ε := by
    obtain ⟨δ,hd,hc⟩ := h ε hε
    refine ⟨δ / w.cost,div_pos hd w.cost_pos,?_⟩
    rintro _ ⟨_,W,Y,_,hy,hY,rfl⟩ _ ⟨_,U,Z,_,hz,hZ,rfl⟩ hδ
    simp only [Allowed.read_radial]
    exact hc (a := a) hy hz hY hZ (fun t =>
      (W.q_dist w a t U).trans ((lt_div_iff₀' w.cost_pos).mp hδ).le) a x
  obtain ⟨D,T,hD,hd,ht,huc,hg⟩ := CompactGraph.complete
    (P.states_compact w a) hG (fun x => read w x)
    (fun x => (read w x).continuous) (fun _ hx _ hy he => state_ext hx hy (fun x _ => he x)) hu
  exact ⟨⟨D,T,hD,hd,ht,huc,hg⟩⟩

def GainControl (P : Protocol ν p) (g : Gain P) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ {s t : ℕ} {W : Allowed P s} {U : Allowed P t} {a : P.menu.A},
    (∀ x, dist (W.q a x) (U.q a x) ≤ δ) → dist (g s W) (g t U) ≤ ε

theorem GainControl.update (h : GainControl P g) (n : ℕ) (i : P.menu.I) :
    UpdateControl P n i g := by
  intro ε hε
  obtain ⟨δ,hd,hu⟩ := Allowed.Follows.moving_uniform n i hε
  obtain ⟨η,he,hg⟩ := h δ hd
  refine ⟨min η δ,lt_min he hd,?_⟩
  intro s t W U Y Z hn a hy hz hY hZ hq
  exact hu (a := a) hy hz hY hZ (fun x => (hq x).trans (min_le_right _ _))
    (hg (a := a) (fun x => (hq x).trans (min_le_left _ _)))

end UniqueCFT.Report.Radial

namespace UniqueCFT.Report.Protocol.Certified

open Radial QFTModel.Ising3D

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {d n : ℕ} (C : P.Certified d n)

include C in
theorem automatic_control (b : P.menu.A) (i : P.menu.I) :
    UpdateControl P n i (fun _ W => W.automatic d n b) := by
  intro ε hε
  obtain ⟨δ,hd,h⟩ := C.update_uniform i hε
  refine ⟨δ,hd,?_⟩
  intro s t W U Y Z hn a hy hz
  exact h (a := a) hy hz

include C in
theorem automatic_map (w : Weight) (a b : P.menu.A) (i : P.menu.I) :
    Nonempty (BlockMap P n w a i (fun _ W => W.automatic d n b)) :=
  (C.automatic_control b i).blockMap w a

end UniqueCFT.Report.Protocol.Certified
end
