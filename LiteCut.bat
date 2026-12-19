@echo off
rem LiteCut launcher: starts litecut.py without a console window.
cd /d "%~dp0"
where pyw >nul 2>nul && (start "" pyw "%~dp0litecut.py" & exit /b 0)
where pythonw >nul 2>nul && (start "" pythonw "%~dp0litecut.py" & exit /b 0)
where python >nul 2>nul && (python "%~dp0litecut.py" & exit /b 0)
echo Python not found. Install it from https://www.python.org/downloads/ and run LiteCut.bat again.
pause
