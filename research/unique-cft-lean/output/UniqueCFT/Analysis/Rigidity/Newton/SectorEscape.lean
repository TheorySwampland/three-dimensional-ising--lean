module

public import UniqueCFT.Analysis.Rigidity.Newton.SectorPath
public import UniqueCFT.Analysis.Rigidity.Newton.SectorBound

/-! Both branches of the short path estimate use the actual
angular interpolation and its weighted speed bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton.Sector.Data

open Set

variable {E : Type*} [NormedAddCommGroup E] {v : E × (ℝ × ℝ) → ℝ} {a : E} {i : Sector}

theorem escape (p : Data i v a) {C : ℝ} (hc : p.C ≤ C) (hd : 40*p.K^2*p.D ≤ C)
    {y : E} (hy : ‖y‖ < p.R) {r : ℝ} (hr : r ∈ Icc (0:ℝ) p.R)
    {u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) {β : ℝ} (hb : β ∈ Ioc (0:ℝ) p.α) :
    Escape (centered a v) y (i.point r u) r C β :=
  p.escape_of_speed hc hd hy hr hu hb (fun _ hs _ ht =>
    drift_speed_same p.regular i hy hr hu hs ht)

end UniqueCFT.Rigidity.Newton.Sector.Data
end
