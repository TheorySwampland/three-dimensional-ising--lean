module

public import UniqueCFT.Model.Report.PolymerJet
public import UniqueCFT.Model.Report.PolymerAccess
public import UniqueCFT.Lattice.Report.Polymer.Mobile

/-! A common lower threshold on the odd block ratio and a common
upper weight work at every point of every actual block domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Set
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Radial.Weight} {a : P.menu.A}

set_option synthInstance.maxHeartbeats 100000

def JetCharts (P : Protocol ν p) : Prop :=
  ∃ r > (1:ℝ), ∃ N : ℕ, ∀ n ≥ N, Odd n → ∀ w : Radial.Weight,
    w.value < r → w.value^8*(3/4)<1 → ∀ a : P.menu.A, ∀ (D : Radial.Step P n w a)
    (B : Radial.BlockMap P n w a D.slot D.parameter), ∀ u ∈ B.domain,
      Nonempty (Radial.JetChart D B u)

namespace RealSpace

variable {r s : ℝ} [Fact (1 < r)] [Fact (1 < s)] {D : Radial.Step P n w a}
    {hr : w.value < r} {hs : r < s}

theorem Furnished.jet_chart (h : Furnished D hr hs)
    (B : Radial.BlockMap P n w a D.slot D.parameter)
    (hn : 32 ≤ n) (ho : Odd n) (hw : w.value^8*(3/4)<1)
    {K : Set (RealSpace P.menu.A r)} (hk : IsCompact K)
    (hcover : P.states w a ⊆ embedding a w hr '' K)
    {u : Radial.Space P.menu.A} (hu : u ∈ B.domain) :
    Nonempty (Radial.JetChart D B u) := by
  obtain ⟨x,hx,rfl⟩ := hcover (B.source hu)
  obtain ⟨Q,δ,M,τ,hf⟩ := h x (accessible D B ho hk hcover hu)
  refine hf.jet_chart B hn hw hk ?_ hx hu
  refine union_subset (B.source.trans hcover) ?_
  rintro _ ⟨v,hv,rfl⟩
  exact hcover (B.target hv)

end RealSpace

theorem jet_charts_of_fitted (P : Protocol ν p)
    (hfit : ∀ {n : ℕ} {w : Radial.Weight} {a : P.menu.A}
      (D : Radial.Step P n w a), 16 ≤ n →
      ∀ {r s t C L : ℝ} [Fact (1 < r)] [Fact (1 < s)]
      (hr : w.value < r) (hs : r < s), s < t → 0 < C → Gate.Price n r C →
      (∀ f : (Site → P.menu.A) → ℂ, Controlled radius f (displayBound P) →
        (∀ b, P.menu.floor/2 ≤ (f b).re) → Controlled t (fun b => Complex.log (f b)) L) →
        RealSpace.Furnished D hr hs) : JetCharts P := by
  obtain ⟨t,L,ht,_,_,hclip⟩ :=
    Controlled.log_bound radius_gt (half_pos P.menu.pos) (displayBound_pos P)
  obtain ⟨t',M,ht',_,hstate⟩ := actual_states P
  obtain ⟨r,hr,hrr⟩ := exists_between (lt_min ht ht')
  obtain ⟨hrt,hrt'⟩ := lt_min_iff.mp hrr
  obtain ⟨s,hs,hst⟩ := exists_between hrt
  let : Fact (1 < r) := ⟨hr⟩
  let : Fact (1 < s) := ⟨hr.trans hs⟩
  obtain ⟨N,hN⟩ := gate_cost hr
  refine ⟨r,hr,max N 32,?_⟩
  intro n hn ho w hw hw' a D B u hu
  have hn' : 32 ≤ n := (le_max_right N 32).trans hn
  obtain ⟨C,hC,hprice⟩ := hN n ((le_max_left N 32).trans hn)
  have hf := hfit D ((by decide : 16 ≤ 32).trans hn') hw hs hst hC hprice (hclip P.menu.A a)
  exact hf.jet_chart B hn' ho hw' (RealSpace.compact hrt' M) (hstate r hrt' w hw a) hu

end UniqueCFT.Report.Polymer
end
