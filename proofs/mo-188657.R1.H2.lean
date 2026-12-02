import OMAReductions.R_mo_188657_R1

/-! Reverse the unique geodesic between a point and its image. Its midpoint
has the same parameter under reversal, so it is fixed by the isometry. -/

theorem OMA.solution : OMA.R_mo_188657_R1.H2 := by
  intro X _ _ ge f hf hperiod
  obtain ⟨x⟩ := ‹Nonempty X›
  have hfx : f (f x) = x := congrFun hperiod x
  let d := dist x (f x)
  have hd : 0 ≤ d := dist_nonneg
  let I := Set.Icc (0 : ℝ) d
  let rev (t : I) : I := ⟨d - t, sub_nonneg.mpr t.2.2, sub_le_self _ t.2.1⟩
  have hrev : Isometry rev := by
    apply isometry_iff_dist_eq.mpr
    intro s t
    change |(d - s.val) - (d - t.val)| = |s.val - t.val|
    rw [show (d - s.val) - (d - t.val) = t.val - s.val by ring, abs_sub_comm]
  obtain ⟨γ, ⟨hγ, h0, h1⟩, unique⟩ := ge x (f x)
  have hpath : (fun t : I => f (γ (rev t))) = γ := by
    apply unique
    refine ⟨hf.comp (hγ.comp hrev), ?_, ?_⟩
    · rw [show rev ⟨0, le_rfl, hd⟩ = ⟨d, hd, le_rfl⟩ by ext; simp [rev], h1, hfx]
    · rw [show rev ⟨d, hd, le_rfl⟩ = ⟨0, le_rfl, hd⟩ by ext; simp [rev], h0]
  let mid : I := ⟨d / 2, by linarith, by linarith⟩
  have hm : rev mid = mid := Subtype.ext (by change d - d / 2 = d / 2; ring)
  exact ⟨γ mid, by simpa only [hm] using congrFun hpath mid⟩
