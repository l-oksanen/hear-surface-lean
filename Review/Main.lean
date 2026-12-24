import VersoManual
import Doc

open Verso.Genre Manual

/-- One HTML page per section and per subsection, no TeX. -/
def config : RenderConfig where
  emitTeX := false
  emitHtmlSingle := .no
  emitHtmlMulti := .immediately
  htmlDepth := 2

def main (args : List String) : IO UInt32 :=
  manualMain (%doc Doc) (options := args) (config := config)

-- Renders the review document, as `lake lean Main.lean` does, with no executable to link.
#eval do
  let code ← main []
  if code != 0 then
    throw <| IO.userError s!"rendering the review document failed with exit code {code}"
