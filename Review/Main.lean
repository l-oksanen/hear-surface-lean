module

meta import VersoManual
meta import Review

open Verso.Genre Manual
open Verso.Output Html

/-- One HTML page per section and per subsection, no TeX, into `Review/_out`; with the stylesheet in
`style`. -/
meta def config : RenderConfig where
  destination := "Review/_out"
  extraFilesHtml := [("Review/style", "style")]
  extraHead := #[html%{<link rel="stylesheet" href="style/review.css"/>}]
  emitTeX := false
  emitHtmlSingle := .no
  emitHtmlMulti := .immediately
  htmlDepth := 2

meta def main (args : List String) : IO UInt32 :=
  manualMain (%doc Review) (options := args) (config := config)

-- Renders the review document, as `lake lean Review/Main.lean` does, with no executable to link.
#eval do
  let code ← main []
  if code != 0 then
    throw <| IO.userError s!"rendering the review document failed with exit code {code}"
