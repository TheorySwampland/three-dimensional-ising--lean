module

public import UniqueCFT.Analysis.Rigidity.Newton.Solves
public import UniqueCFT.Analysis.Rigidity.Newton.Pure
public import UniqueCFT.Analysis.Rigidity.Newton.WindowData
public import UniqueCFT.Analysis.Rigidity.Newton.WindowPull
public import UniqueCFT.Analysis.Rigidity.Newton.CoverMono

/-! The Newton window reduces the angular order, including on
its central axis. Its two endpoints have nonzero leading value, so
the lower-order solution pulls back on a full centered interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {f : (E × ℝ) × ℝ → ℝ} {a : E} {m : ℕ}

theorem Data.pattern (d : Data f a m) (ha : a ∈ A)
    (hd : ∀ᶠ y in 𝓝 a, y ∈ A → Detects A y) (ih : Solves A m) :
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ CenterPattern f y m := by
  rcases d.indices.eq_empty_or_nonempty with hi|hi
  · exact frequently_nhds_iff.mpr fun _ h _ => ⟨a,h,ha,d.pure hi⟩
  obtain ⟨s⟩ := d.scale_exists hi
  obtain ⟨M,hM,ρ,hρ,hl,hu,hw⟩ := s.window
  have hp : -M < M := neg_lt_self (one_pos.trans_le hM)
  have hm := ih (f := s.reduced) ha hd hp (fun u _ => s.analytic u) hl hu
    (fun u _ => s.drop u)
  apply (hm.and_eventually hw).mono
  rintro y ⟨⟨hy,⟨q⟩⟩,hw'⟩
  exact ⟨hy,ρ,hρ,hw'.pull (q.mono (Nat.le_succ _))⟩

end UniqueCFT.Rigidity.Newton
end
