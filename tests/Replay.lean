import Microscaling.GGML.Replay

/- Check the natural-number boundary even for values impossible to represent
in a fixed-width hex field. The formal decoder must itself reject them. -/
open MX.GGML

private def zeroPacket : Packet := ⟨List.replicate 17 0, List.replicate 34 0, 0⟩

private def invalid (p : Packet) := (Capture.mk .split 32 [p]).replay = .malformed

example : (Capture.mk .split 0 []).replay = .malformed := by decide +kernel
example : (Capture.mk .split 31 [zeroPacket]).replay = .malformed := by decide +kernel
example : invalid { zeroPacket with word := 2^32 } := by unfold invalid; decide +kernel
example : invalid { zeroPacket with mx := 256 :: List.replicate 16 0 } := by
  unfold invalid; decide +kernel
example : invalid { zeroPacket with mx := 255 :: List.replicate 16 0 } := by
  unfold invalid; decide +kernel
example : invalid { zeroPacket with q8 := List.replicate 33 0 ++ [256] } := by
  unfold invalid; decide +kernel
example : invalid { zeroPacket with q8 := [0, 124] ++ List.replicate 32 0 } := by
  unfold invalid; decide +kernel
example : invalid ⟨List.replicate 16 0, List.replicate 35 0, 0⟩ := by
  unfold invalid; decide +kernel
