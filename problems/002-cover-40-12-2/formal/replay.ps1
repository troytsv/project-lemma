# Historical checkpoint replay. See VERIFICATION.md for the publication gate.
$ErrorActionPreference='Stop'
$repo=(Resolve-Path (Join-Path $PSScriptRoot '../../..')).Path
$old=Join-Path $repo 'problems/001-mills-number-14/formal'
$paths=@((Join-Path $old '.lake/build/lib/lean'))
foreach($pkg in (Get-ChildItem (Join-Path $old '.lake/packages') -Directory)){
  $lib=Join-Path $pkg.FullName '.lake/build/lib/lean'
  if(Test-Path $lib){ $paths+=$lib }
}
$env:LEAN_PATH=$paths -join [IO.Path]::PathSeparator
$lean=Join-Path (Split-Path $repo) '.tools/lean-4.36.0-windows/bin/lean.exe'
if(!(Test-Path $lean)){$lean=(Get-Command lean).Source}
& $lean --version
foreach($name in @('Bipartite.lean','Checkpoint.lean')){
  $info=[Diagnostics.ProcessStartInfo]::new($lean)
  $info.UseShellExecute=$false
  foreach($arg in @('-j1','-DwarningAsError=true',(Join-Path $PSScriptRoot $name))){$info.ArgumentList.Add($arg)}
  $info.RedirectStandardOutput=$true
  $proc=[Diagnostics.Process]::Start($info)
  $result=$proc.StandardOutput.ReadToEnd()
  $proc.WaitForExit()
  Write-Output $result.TrimEnd()
  if($proc.ExitCode){exit $proc.ExitCode}
  if($result -match 'sorryAx|Lean\.ofReduceBool'){throw "Unapproved axiom in $name"}
  Write-Output "$name CPU seconds $($proc.TotalProcessorTime.TotalSeconds)"
}
